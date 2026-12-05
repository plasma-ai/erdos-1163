module

public import Erdos1162.KleinBlock
public import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow

/-!
# Pair partitions of a quartet

`quartetPairingOnFour : S₄ → S₃` records the action of permutations of four points on the three
partitions into two pairs; it is surjective with kernel the Klein block
(`quartetPairingOnFour_surjective`, `quartetPairingOnFour_ker`). For a primitive group `D` on four
points, the kernel of `quartetPairing D` is the whole Klein block, identified with the binary plane
by `quartetPairingKernelBinaryEquiv`, and its image has order divisible by three
(`quartet_pairing_range_three_dvd`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv Equiv.Perm MulAction

namespace Erdos1162

/-- The label of the partition of `{0, 1, 2, 3}` into two pairs in which `x` and `y`
form a pair, for `x ≠ y`: the partition pairing `0` with `j` has label `j - 1`. Read as
vectors of `𝔽₂²`, the two pairs of a partition have the same nonzero sum `x xor y`, which
is the `j` of that partition. The value for `x = y` is never used. -/
def pairPartitionLabel (x y : Fin 4) : Fin 3 :=
  ⟨(x.val ^^^ y.val) - 1, by
    have h : x.val ^^^ y.val < 4 := Nat.xor_lt_two_pow (n := 2) x.isLt y.isLt
    omega⟩

/-- The image pairing is determined by the image of the pair containing label `0`. -/
def quartetPairFun (g : Perm (Fin 4)) (i : Fin 3) : Fin 3 :=
  pairPartitionLabel (g 0) (g i.succ)

private theorem quartetPairFun_one : ∀ i : Fin 3, quartetPairFun 1 i = i := by decide

/-- The action of permutations of four points on the three pair partitions is
multiplicative. -/
theorem quartetPairFun_mul_apply : ∀ (g h : Perm (Fin 4)) (i : Fin 3),
    quartetPairFun (g * h) i = quartetPairFun g (quartetPairFun h i) := by
  decide +kernel

/-- Every permutation of the three pair partitions is induced by a permutation of the
four points. -/
theorem exists_quartetPairFun_eq : ∀ h : Perm (Fin 3), ∃ g : Perm (Fin 4),
    ∀ i, quartetPairFun g i = h i := by
  decide +kernel

/-- The permutation of the three pairings induced by a permutation of four labels. -/
def quartetPairingOnFour : Perm (Fin 4) →* Perm (Fin 3) where
  toFun g := {
    toFun := quartetPairFun g
    invFun := quartetPairFun g⁻¹
    left_inv i := by rw [← quartetPairFun_mul_apply, inv_mul_cancel, quartetPairFun_one]
    right_inv i := by rw [← quartetPairFun_mul_apply, mul_inv_cancel, quartetPairFun_one] }
  map_one' := by
    apply Equiv.ext
    exact quartetPairFun_one
  map_mul' g h := by
    apply Equiv.ext
    exact quartetPairFun_mul_apply g h

/-- Every permutation of the three pairings is realized on the original quartet. -/
theorem quartetPairingOnFour_surjective : Function.Surjective quartetPairingOnFour := by
  intro h
  obtain ⟨g,hg⟩ := exists_quartetPairFun_eq h
  exact ⟨g, Equiv.ext hg⟩

private theorem quartet_pair_fun_fixed_cases : ∀ g : Perm (Fin 4),
    (∀ i, quartetPairFun g i = i) →
      g = 1 ∨ g = swap 0 1 * swap 2 3 ∨ g = swap 0 2 * swap 1 3 ∨
        g = swap 0 3 * swap 1 2 := by decide

private theorem quartet_double_swap_mem_kleinBlock {x y z t : Fin 4}
    (h : [x, y, z, t].Nodup) : swap x y * swap z t ∈ kleinBlock := by
  let g := swap x y * swap z t
  have hc : g.cycleType = {2, 2} := cycleType_swap_mul_swap_of_nodup h
  have hA : g ∈ alternatingGroup (Fin 4) := by
    simp [mem_alternatingGroup, sign_of_cycleType, hc, ← Units.val_inj]
  exact ⟨⟨g, hA⟩, Subgroup.subset_closure hc, rfl⟩

/-- The pairing kernel is the existing literal Klein block. -/
theorem quartetPairingOnFour_ker : quartetPairingOnFour.ker = kleinBlock := by
  apply Subgroup.eq_of_le_of_card_ge
  · intro g hg
    have he : ∀ i, quartetPairFun g i = i := fun i =>
      congrArg (fun p : Perm (Fin 3) => p i) (MonoidHom.mem_ker.mp hg)
    rcases quartet_pair_fun_fixed_cases g he with rfl | rfl | rfl | rfl
    · exact kleinBlock.one_mem
    · exact quartet_double_swap_mem_kleinBlock (by decide)
    · exact quartet_double_swap_mem_kleinBlock (by decide)
    · exact quartet_double_swap_mem_kleinBlock (by decide)
  · have h := quartetPairingOnFour.ker.card_eq_card_quotient_mul_card_subgroup
    let e := QuotientGroup.quotientKerEquivOfSurjective quartetPairingOnFour quartetPairingOnFour_surjective
    rw [Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin, Nat.card_perm, Nat.card_fin] at h
    rw [show (4 : ℕ).factorial = 24 by decide, show (3 : ℕ).factorial = 6 by decide] at h
    rw [card_kleinBlock]
    omega

section PrimitiveQuartet

variable {X : Type} [Finite X] (D : Subgroup (Perm X)) (hsize : Nat.card X = 4)

/-- Relabel the given four-point action on `Fin 4`. -/
noncomputable abbrev quartetRelabel : D →* Perm (Fin 4) :=
  (((Finite.equivFin X).trans (finCongr hsize)).permCongrHom.toMonoidHom).comp D.subtype

private theorem quartetRelabel_injective : Function.Injective (quartetRelabel D hsize) :=
  ((Finite.equivFin X).trans (finCongr hsize)).permCongrHom.injective.comp Subtype.val_injective

/-- The actual component acts on the three pairings of its relabelled quartet. -/
noncomputable def quartetPairing : D →* Perm (Fin 3) :=
  quartetPairingOnFour.comp (quartetRelabel D hsize)

/-- The original pairing kernel embeds into the existing Klein block. -/
noncomputable def quartetKernelToKlein : (quartetPairing D hsize).rangeRestrict.ker →* kleinBlock :=
  ((quartetRelabel D hsize).comp (quartetPairing D hsize).rangeRestrict.ker.subtype).codRestrict _
    (fun k => by
      rw [← quartetPairingOnFour_ker]
      change quartetPairingOnFour (quartetRelabel D hsize k.val) = 1
      exact congrArg Subtype.val k.property)

theorem quartetKernelToKlein_injective :
    Function.Injective (quartetKernelToKlein D hsize) :=
  fun _ _ h => Subtype.ext (quartetRelabel_injective D hsize (congrArg Subtype.val h))

private theorem quartet_pairing_range_card_dvd : Nat.card (quartetPairing D hsize).range ∣ 6 := by
  have h := (quartetPairing D hsize).range.card_subgroup_dvd_card
  rwa [Nat.card_perm, Nat.card_fin, show (3 : ℕ).factorial = 6 by decide] at h

private theorem quartet_pairing_card_mul :
    Nat.card D = Nat.card (quartetPairing D hsize).range *
      Nat.card (quartetPairing D hsize).rangeRestrict.ker := by
  let η := quartetPairing D hsize
  let φ := η.rangeRestrict
  let e := QuotientGroup.quotientKerEquivOfSurjective φ η.rangeRestrict_surjective
  have h := φ.ker.card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_congr e.toEquiv] at h
  exact h

private theorem quartet_degree_dvd_order {G Y : Type} [Group G] [Finite G] [Finite Y]
    [MulAction G Y] [IsPretransitive G Y] (x : Y) : Nat.card Y ∣ Nat.card G := by
  have h := (stabilizer G x).card_eq_card_quotient_mul_card_subgroup
  rw [← Subgroup.index, index_stabilizer_of_transitive G x] at h
  exact ⟨Nat.card (stabilizer G x), h⟩

variable [IsPreprimitive D X]

/-- A primitive quartet contains the whole Klein translation kernel. -/
theorem quartet_pairing_kernel_card : Nat.card (quartetPairing D hsize).rangeRestrict.ker = 4 := by
  classical
  let φ := (quartetPairing D hsize).rangeRestrict
  let : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hE : Nat.card φ.ker ≠ 1 := by
    intro hk
    have h := quartet_degree_dvd_order (G := D) x
    rw [hsize, quartet_pairing_card_mul D hsize, hk, mul_one] at h
    exact (by decide : ¬ (4 : ℕ) ∣ 6) (h.trans (quartet_pairing_range_card_dvd D hsize))
  let : Nontrivial φ.ker := Finite.one_lt_card_iff_nontrivial.mp
    (lt_of_le_of_ne (Nat.succ_le_of_lt Nat.card_pos) (Ne.symm hE))
  obtain ⟨n,hn⟩ := exists_ne (1 : φ.ker)
  have hfix : MulAction.fixedPoints φ.ker X ≠ Set.univ := by
    intro he
    apply hn
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro z
    have hz : z ∈ MulAction.fixedPoints φ.ker X := he.symm ▸ Set.mem_univ z
    exact MulAction.mem_fixedPoints.mp hz n
  let : IsPretransitive φ.ker X := IsQuasiPreprimitive.isPretransitive_of_normal hfix
  have hl := quartet_degree_dvd_order (G := φ.ker) x
  rw [hsize] at hl
  have hu := Nat.card_le_card_of_injective _ (quartetKernelToKlein_injective D hsize)
  rw [card_kleinBlock] at hu
  exact le_antisymm hu (Nat.le_of_dvd Nat.card_pos hl)

theorem quartetKernelToKlein_surjective : Function.Surjective (quartetKernelToKlein D hsize) := by
  let : Fintype (quartetPairing D hsize).rangeRestrict.ker := Fintype.ofFinite _
  let : Fintype kleinBlock := Fintype.ofFinite _
  exact ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨quartetKernelToKlein_injective D hsize, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        quartet_pairing_kernel_card D hsize, card_kleinBlock]⟩).2

/-- The actual kernel of the primitive component's pairing action is the existing
binary plane, with its group law and label embedding retained. -/
noncomputable def quartetPairingKernelBinaryEquiv :
    (quartetPairing D hsize).rangeRestrict.ker ≃* Multiplicative (Fin 2 → ZMod 2) :=
  (MulEquiv.ofBijective (quartetKernelToKlein D hsize)
    ⟨quartetKernelToKlein_injective D hsize, quartetKernelToKlein_surjective D hsize⟩).trans
      kleinBlockBinaryEquiv

include hsize in
private theorem quartet_not_two_group : ¬ IsPGroup 2 D := by
  intro hD
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let : Group.IsNilpotent D := hD.isNilpotent
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let H := stabilizer D x
  have hmax : IsCoatom H := IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive (G := D) x
  let : H.Normal := Subgroup.NormalizerCondition.normal_of_coatom H
    (Group.normalizerCondition_of_isNilpotent (G := D)) hmax
  have hbot : H = ⊥ := by
    apply bot_unique
    intro h hh
    change h = 1
    apply Subtype.ext
    apply Equiv.ext
    intro y
    change h • y = y
    obtain ⟨a,ha⟩ := MulAction.exists_smul_eq D x y
    have hz : a⁻¹*h*a ∈ H := by
      simpa only [inv_inv] using (inferInstance : H.Normal).conj_mem h hh a⁻¹
    have hf : (a⁻¹*h*a) • x = x := hz
    rw [mul_smul, mul_smul, ha] at hf
    have he := congrArg (a • ·) hf
    simpa only [smul_inv_smul, ha] using he
  have hcard := H.card_mul_index
  rw [hbot, Subgroup.card_bot, one_mul] at hcard
  have hidx : H.index = 4 := (index_stabilizer_of_transitive D x).trans hsize
  rw [← hbot, hidx] at hcard
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' 2 (by rw [← hcard]; decide)
  let L := Subgroup.zpowers g
  have hL : Nat.card L = 2 := (Nat.card_zpowers g).trans hg
  have hlo : H < L := by
    rw [hbot]
    apply bot_lt_iff_ne_bot.mpr
    intro he
    rw [he, Subgroup.card_bot] at hL
    omega
  have htop := hmax.2 L hlo
  rw [htop, Subgroup.card_top] at hL
  omega

/-- The pairing quotient of a primitive quartet has a nontrivial cubic part. -/
theorem quartet_pairing_range_three_dvd : 3 ∣ Nat.card (quartetPairing D hsize).range := by
  by_contra h
  have hd := quartet_pairing_range_card_dvd D hsize
  have hle := Nat.le_of_dvd (by decide : 0 < 6) hd
  have hcases : ∀ n : Fin 7, (n : ℕ) ∣ 6 → ¬ 3 ∣ (n : ℕ) →
      (n : ℕ) = 1 ∨ (n : ℕ) = 2 := by decide
  have hc := hcases ⟨Nat.card (quartetPairing D hsize).range, Nat.lt_succ_of_le hle⟩ hd h
  change Nat.card (quartetPairing D hsize).range = 1 ∨
    Nat.card (quartetPairing D hsize).range = 2 at hc
  have hD := quartet_pairing_card_mul D hsize
  rw [quartet_pairing_kernel_card D hsize] at hD
  apply quartet_not_two_group D hsize
  rcases hc with hc | hc
  · exact IsPGroup.of_card (n := 2) (by rw [hD, hc]; decide)
  · exact IsPGroup.of_card (n := 3) (by rw [hD, hc]; decide)

end PrimitiveQuartet

/-- info: 'Erdos1162.quartet_pairing_range_three_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quartet_pairing_range_three_dvd

end Erdos1162
