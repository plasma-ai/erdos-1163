module

public import Erdos1162.TenAffineFiveDeletion
import all Erdos1162.TenAffineFiveDeletion
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.IntervalCases

/-!
# Translation kernels of ten-point affine actions

A transitive `U ≤ S_10` of order `5 · 2^d` has a minimal block of size two
(`ten_pair_block_of_five_times_binary_order`). For any transitive `U ≤ S_10` with a two-block chart
over `R ≤ S_5` and a normal subgroup of order five in `R`,
`ten_affine_translation_kernel_card_or_pair` gives a minimal pair block or a translation kernel of
order 25. In the latter case the kernel is the product of both translation groups and contains its
centralizer, and minimal normality gives both polynomial forward bounds
(`ten_affine_full_irreducible_polynomial`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv MulAction

namespace Erdos1162

open WreathProduct

private theorem exists_pair_block_over_index_ten {G : Type} [Group G] [Finite G]
    (S : Subgroup G) (hS : S.index = 10) {d : ℕ} (hG : Nat.card G = 5*2^d) :
    ∃ B : Subgroup G, S ⋖ B ∧ B < ⊤ ∧ S.relIndex B = 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsize := S.card_mul_index
  rw [hS,hG] at hsize
  have hsP : IsPGroup 2 S := IsPGroup.of_card_dvd_pow (n := d)
    ⟨2,by omega⟩
  obtain ⟨B,hSB⟩ := hsP.exists_le_sylow
  have hd : 2^d ∣ Nat.card B := B.pow_dvd_card_of_pow_dvd_card
    (hG.symm ▸ dvd_mul_left _ _)
  obtain ⟨j,hj⟩ := hd
  have hBsize := B.1.card_mul_index
  rw [hj,hG] at hBsize
  have hmul' : 2^d*(j*B.1.index) = 2^d*5 := by
    rw [← Nat.mul_assoc,mul_comm (2^d) 5]
    exact hBsize
  have hmul : j*B.1.index = 5 :=
    Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hmul'
  have hi : B.1.index ∣ 5 := ⟨j,by rw [mul_comm,hmul]⟩
  have hi5 : B.1.index = 5 := by
    rcases (Nat.dvd_prime Nat.prime_five).mp hi with h | h
    · have e := B.1.card_mul_index
      rw [h,mul_one,hG] at e
      have hfives : 5 ∣ Nat.card B := ⟨2^d,e⟩
      obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp B.isPGroup'
      rw [hk] at hfives
      exact False.elim ((by decide : ¬ 5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow hfives))
    · exact h
  have hrel := Subgroup.relIndex_mul_index hSB
  rw [hi5,hS] at hrel
  have hrel2 : S.relIndex B.1 = 2 := by omega
  have hcov : S ⋖ B.1 := by
    refine ⟨lt_of_le_of_ne hSB (?_ : S ≠ B.1),?_⟩
    · intro h
      rw [h,Subgroup.relIndex_self] at hrel2
      omega
    · intro C hSC hCB
      have hc := Subgroup.relIndex_mul_relIndex S C B.1 hSC.le hCB.le
      rw [hrel2] at hc
      have hds : S.relIndex C ∣ 2 := ⟨C.relIndex B.1,hc.symm⟩
      rcases (Nat.dvd_prime Nat.prime_two).mp hds with h | h
      · exact hSC.not_ge (Subgroup.relIndex_eq_one.mp h)
      · rw [h] at hc
        exact hCB.not_ge (Subgroup.relIndex_eq_one.mp (by omega))
  have hb : B.1 < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro hh
    rw [hh,Subgroup.index_top] at hi5
    omega
  exact ⟨B,hcov,hb,hrel2⟩

/-- A transitive group of order five times a power of two has a system of
five original pairs, obtained from a Sylow two-subgroup containing a point
stabilizer. -/
theorem ten_pair_block_of_five_times_binary_order (U : Subgroup (Perm (Fin 10)))
    [IsPretransitive U (Fin 10)] {d : ℕ} (hU : Nat.card U = 5*2^d) :
    HasOriginalTenPairBlock U := by
  let x : Fin 10 := 0
  let S := stabilizer U x
  have hS : S.index = 10 := (index_stabilizer_of_transitive U x).trans (Nat.card_fin 10)
  obtain ⟨B,hcov,hB,hrel⟩ := exists_pair_block_over_index_ten S hS hU
  exact ⟨inferInstance,x,orbit B x,isMinimalBlock_orbit hcov hB.ne,
    (card_orbit_eq_relIndex B x).trans hrel⟩

private theorem card_two_block_scalar_wreath : Nat.card (TwoBlockWreath (ZMod 5)ˣ) = 32 := by
  let e : TwoBlockWreath (ZMod 5)ˣ ≃ (Fin 2 → (ZMod 5)ˣ) × TwoBlockTop :=
    ⟨fun w => (w.left,w.right),fun w => ⟨w.1,w.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e,Nat.card_prod,Nat.card_fun,card_five_units,Nat.card_fin,
    Nat.card_perm,Nat.card_fin]
  decide

/-- Outside the already counted pair block family, the normal translation
kernel of a two-five affine action has the full order twenty-five. -/
theorem ten_affine_translation_kernel_card_or_pair
    (U : Subgroup (Perm (Fin 10))) [IsPretransitive U (Fin 10)] (R : Subgroup (Perm (Fin 5)))
    (B : ActualTwoBlockWreathChart U R) (P : Subgroup R) [P.Normal] (hP : Nat.card P = 5) :
    HasOriginalTenPairBlock U ∨
      Nat.card (((WreathProduct.map (QuotientGroup.mk' P)).comp B.hom).ker) = 25 := by
  let φ := QuotientGroup.mk' P
  let ψ := (WreathProduct.map φ).comp B.hom
  let K := ψ.ker
  let g := MonoidHom.pi (WreathProduct.kernelCoordinate B.hom φ)
  have hd := Subgroup.card_dvd_of_injective g
    (WreathProduct.pi_kernelCoordinate_injective B.injective φ)
  have hk : Nat.card K ∣ 25 := by
    have h : Nat.card (Fin 2 → φ.ker) = 25 := by
      rw [Nat.card_fun,Nat.card_fin,QuotientGroup.ker_mk',hP]
      decide
    rwa [h] at hd
  obtain ⟨j,hj⟩ := normal_prime_cycle_quotient_units_embedding (by decide : Nat.Prime 5) R P hP
  let f := (WreathProduct.map j).comp (QuotientGroup.kerLift ψ)
  have hf : Function.Injective f :=
    (WreathProduct.map_injective hj).comp (QuotientGroup.kerLift_injective ψ)
  have hq : Nat.card (U ⧸ K) ∣ 32 := by
    simpa only [card_two_block_scalar_wreath] using Subgroup.card_dvd_of_injective f hf
  obtain ⟨d,_,hq⟩ := (Nat.dvd_prime_pow (p := 2) (m := 5) Nat.prime_two).mp hq
  have hm := K.card_eq_card_quotient_mul_card_subgroup
  rw [hq] at hm
  have hfive : 5 ∣ Nat.card U := by
    have h := (stabilizer U (0 : Fin 10)).index_dvd_card
    rw [index_stabilizer_of_transitive,Nat.card_fin] at h
    exact (by decide : 5 ∣ 10).trans h
  have hpos : 0 < Nat.card K := Nat.card_pos
  have hle := Nat.le_of_dvd (by decide : 0 < 25) hk
  have hc : ∀ q : Fin 26, q.val ∣ 25 → q.val = 1 ∨ q.val = 5 ∨ q.val = 25 := by decide +kernel
  rcases hc ⟨Nat.card K,by omega⟩ hk with h | h | h
  · change Nat.card K = 1 at h
    rw [h,mul_one] at hm
    rw [hm] at hfive
    exact False.elim ((by decide : ¬ 5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow hfive))
  · change Nat.card K = 5 at h
    rw [h,mul_comm] at hm
    exact Or.inl (ten_pair_block_of_five_times_binary_order U hm)
  · exact Or.inr h

namespace ActualTwoBlockWreathChart

variable {U D : Type} [Group U] [Group D] (B : ActualTwoBlockWreathChart U D)
  (P : Subgroup D) [P.Normal]

abbrev translationKernel := ((WreathProduct.map (QuotientGroup.mk' P)).comp B.hom).ker

def translationCoordinates : B.translationKernel P →* (Fin 2 → (QuotientGroup.mk' P).ker) :=
  MonoidHom.pi (WreathProduct.kernelCoordinate B.hom (QuotientGroup.mk' P))

theorem translationCoordinates_injective : Function.Injective (B.translationCoordinates P) :=
  WreathProduct.pi_kernelCoordinate_injective B.injective _

theorem translationCoordinates_surjective [Finite U] [Finite D] (hP : Nat.card P = 5)
    (h25 : Nat.card (B.translationKernel P) = 25) :
    Function.Surjective (B.translationCoordinates P) := by
  classical
  let : Fintype (B.translationKernel P) := Fintype.ofFinite _
  let : Fintype (QuotientGroup.mk' P).ker := Fintype.ofFinite _
  exact ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨B.translationCoordinates_injective P,by
      rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_fun,Nat.card_fin,
        QuotientGroup.ker_mk',hP,h25]; decide⟩).2

theorem translationCoordinates_conj (g : U) (a : B.translationKernel P) (i : Fin 2) :
    (B.translationCoordinates P (MulAut.conjNormal g a) i).val =
      (B.hom g).left i * (B.translationCoordinates P a ((B.hom g).right⁻¹ • i)).val *
        ((B.hom g).left i)⁻¹ := by
  exact congrArg (fun w : TwoBlockWreath D => w.left i)
    (WreathProduct.conj_eq_inl_of_mem_ker a.property g)


end ActualTwoBlockWreathChart

/-- Independent translations in both five-point blocks have centralizer
contained in the translations. -/
theorem ten_affine_full_translation_self_centralizing
    {U : Type} [Group U] [Finite U] (R : Subgroup (Perm (Fin 5)))
    (B : ActualTwoBlockWreathChart U R) (P : Subgroup R) [P.Normal] (hP : Nat.card P = 5)
    (h25 : Nat.card (B.translationKernel P) = 25) :
    Subgroup.centralizer (B.translationKernel P : Set U) ≤ B.translationKernel P := by
  classical
  let φ := QuotientGroup.mk' P
  have hsize : Nat.card φ.ker = 5 := (congrArg (fun S : Subgroup R => Nat.card S)
    (QuotientGroup.ker_mk' P)).trans hP
  let : Nontrivial φ.ker := Finite.one_lt_card_iff_nontrivial.mp (by rw [hsize]; decide)
  intro g hg
  have hconj (a : B.translationKernel P) : MulAut.conjNormal g a = a := by
    apply Subtype.ext
    change g*a.val*g⁻¹ = a.val
    rw [← Subgroup.mem_centralizer_iff.mp hg a.val a.property,mul_assoc,mul_inv_cancel,mul_one]
  have hright : (B.hom g).right = 1 := by
    rcases two_block_perm_eq_one_or_swap (B.hom g).right with h | hs
    · exact h
    · obtain ⟨z,hz⟩ := exists_ne (1 : φ.ker)
      let v : Fin 2 → φ.ker := fun i => if i = 0 then 1 else z
      obtain ⟨a,ha⟩ := B.translationCoordinates_surjective P hP h25 v
      have h := B.translationCoordinates_conj P g a 0
      rw [hconj a,ha,hs] at h
      have hswap : (Equiv.swap (0 : Fin 2) 1)⁻¹ • (0 : Fin 2) = 1 := by decide
      rw [hswap] at h
      have hzero : v 0 = 1 := by simp [v]
      have hone : v 1 = z := by simp [v]
      rw [hzero,hone] at h
      have hz1 : z.val = 1 := by
        have he := congrArg (fun x => ((B.hom g).left 0)⁻¹*x*(B.hom g).left 0) h.symm
        simpa only [Subgroup.coe_one,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one,one_mul] using he
      exact (hz (Subtype.ext hz1)).elim
  apply WreathProduct.mem_ker_map_comp.mpr
  refine ⟨hright,fun i => ?_⟩
  rw [QuotientGroup.ker_mk']
  rw [← centralizer_eq_self_of_card_eq_prime (by decide : Nat.Prime 5) P hP]
  apply Subgroup.mem_centralizer_iff.mpr
  intro z hz
  have hz' : z ∈ φ.ker := (QuotientGroup.ker_mk' P).symm ▸ hz
  obtain ⟨a,ha⟩ := B.translationCoordinates_surjective P hP h25 (fun _ => ⟨z,hz'⟩)
  have h := B.translationCoordinates_conj P g a i
  rw [hconj a,ha] at h
  change z = (B.hom g).left i*z*((B.hom g).left i)⁻¹ at h
  have he := congrArg (fun x => x*(B.hom g).left i) h
  simpa only [mul_assoc,inv_mul_cancel,mul_one] using he

/-- A full translation group with no proper nontrivial invariant subgroup
has the additive width-eight comparison. -/
theorem ten_affine_full_irreducible_polynomial
    (U : Subgroup (Perm (Fin 10))) (R : Subgroup (Perm (Fin 5)))
    (B : ActualTwoBlockWreathChart U R) (P : Subgroup R) [P.Normal] (hP : Nat.card P = 5)
    (h25 : Nat.card (B.translationKernel P) = 25)
    (hmin : ∀ N : Subgroup U, N.Normal → N ≤ B.translationKernel P →
      N = ⊥ ∨ N = B.translationKernel P) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) ∧
      OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) :=
  ten_two_five_affine_minimal_polynomial U R B P hP hmin
    (ten_affine_full_translation_self_centralizing R B P hP h25)

end Erdos1162

/-- info: 'Erdos1162.ten_affine_translation_kernel_card_or_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.ten_affine_translation_kernel_card_or_pair

/-- info: 'Erdos1162.ten_affine_full_irreducible_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.ten_affine_full_irreducible_polynomial
