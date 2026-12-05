module

public import Erdos1162.CyclicBlockCoordinates
public import Mathlib.GroupTheory.Index
import Erdos1162.EightPointFourCycles
import Mathlib.GroupTheory.Subgroup.Center

/-!
# Block sections and centres of quotients over binary blocks

For a group `U` with cyclic block coordinates on blocks of size two, block kernel `K` and a normal
subgroup `N`, `blockSectionMap` maps the block group onto `U ⧸ (K ⊔ N)`. If the block group is
transitive and the centre lies in `K`, the centre has order at most two
(`card_center_le_two_of_le_blockKernel`). For transitive 2-groups on eight blocks with a block
permutation of order more than two, `card_center_quotient_le_four_mul_card_center_blockSection`
bounds the centre of `U ⧸ N` by four times that of `U ⧸ (K ⊔ N)`.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.CyclicBlockCoordinates

open Equiv

variable {X I : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

section Quotient

variable (N : Subgroup U) [N.Normal]

/-- The block group maps to the quotient by the product of the block kernel and the
normal subgroup, by sending the block permutation of an element to its coset. -/
noncomputable def blockSectionMap : F.blockPerm.range →* U ⧸ (F.blockKernel ⊔ N) :=
  (QuotientGroup.map F.blockKernel (F.blockKernel ⊔ N) (MonoidHom.id U)
    (by simpa only [Subgroup.comap_id] using (show F.blockKernel ≤ F.blockKernel ⊔ N from le_sup_left))).comp
    (QuotientGroup.quotientKerEquivRange F.blockPerm).symm.toMonoidHom

/-- The section map takes a block permutation to the coset of any lift. -/
theorem blockSectionMap_rangeRestrict (u : U) :
    F.blockSectionMap N (F.blockPerm.rangeRestrict u) =
      QuotientGroup.mk' (F.blockKernel ⊔ N) u := by
  have he : (QuotientGroup.quotientKerEquivRange F.blockPerm).symm
      (F.blockPerm.rangeRestrict u) = QuotientGroup.mk' F.blockKernel u := by
    apply (QuotientGroup.quotientKerEquivRange F.blockPerm).injective
    rw [MulEquiv.apply_symm_apply]
    rfl
  unfold blockSectionMap
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, he]
  rfl

/-- Every element of the quotient by the block kernel times the normal subgroup comes
from the block group. -/
theorem blockSectionMap_surjective : Function.Surjective (F.blockSectionMap N) := by
  intro x
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (F.blockKernel ⊔ N) x
  exact ⟨F.blockPerm.rangeRestrict u, F.blockSectionMap_rangeRestrict N u⟩

/-- The index of a normal subgroup factors into its relative index in the block kernel
times the index of the product of the block kernel and the normal subgroup. -/
theorem index_eq_relIndex_blockKernel_mul :
    N.index = (N ⊓ F.blockKernel).relIndex F.blockKernel * (F.blockKernel ⊔ N).index := by
  rw [Subgroup.inf_relIndex_right, ← Subgroup.relIndex_sup_right]
  exact (Subgroup.relIndex_mul_index le_sup_right).symm

end Quotient

private theorem displacement_apply_blockPerm_of_commute (u : U) (k : F.blockKernel)
    (h : Commute u k.val) (i : I) :
    F.displacement k.val (F.blockPerm u i) = F.displacement k.val i := by
  have hc : u * k.val * u⁻¹ = k.val := by rw [h.eq, mul_assoc, mul_inv_cancel, mul_one]
  simpa only [hc, Equiv.Perm.inv_def, Equiv.symm_apply_apply] using
    F.displacement_conj u k.property (F.blockPerm u i)

private theorem eq_of_displacement_eq {k l : F.blockKernel}
    (h : F.displacement k.val = F.displacement l.val) : k = l :=
  F.displacementVector_injective (congrArg Multiplicative.ofAdd h)

/-- If the block group acts transitively and the centre lies in the binary block
kernel, the centre has order at most two. -/
theorem card_center_le_two_of_le_blockKernel [MulAction.IsPretransitive F.blockPerm.range I]
    (hZ : Subgroup.center U ≤ F.blockKernel) : Nat.card (Subgroup.center U) ≤ 2 := by
  classical
  by_cases hI : Nonempty I
  · let i := Classical.choice hI
    let f (z : Subgroup.center U) := F.displacement z.val i
    have hf : Function.Injective f := by
      intro z w he
      apply Subtype.ext
      apply congrArg Subtype.val (F.eq_of_displacement_eq (k := ⟨z.val, hZ z.property⟩)
        (l := ⟨w.val, hZ w.property⟩) ?_)
      funext j
      obtain ⟨p, hp⟩ := MulAction.exists_smul_eq F.blockPerm.range i j
      obtain ⟨u, hu⟩ := p.property
      have hui : F.blockPerm u i = j := by
        rw [hu]
        exact hp
      rw [← hui, F.displacement_apply_blockPerm_of_commute u ⟨z.val, hZ z.property⟩
        (Subgroup.mem_center_iff.mp z.property u) i,
        F.displacement_apply_blockPerm_of_commute u ⟨w.val, hZ w.property⟩
        (Subgroup.mem_center_iff.mp w.property u) i]
      exact he
    simpa using Nat.card_le_card_of_injective f hf
  · let f : Subgroup.center U → ZMod 2 := fun _ => 0
    have hf : Function.Injective f := by
      intro z w _
      apply Subtype.ext
      apply congrArg Subtype.val (F.eq_of_displacement_eq (k := ⟨z.val, hZ z.property⟩)
        (l := ⟨w.val, hZ w.property⟩) ?_)
      funext j
      exact (hI ⟨j⟩).elim
    simpa using Nat.card_le_card_of_injective f hf

section EightBlocks

variable {X : Type} [Finite X] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 (Fin 8)) (N : Subgroup U) [N.Normal]

private def commutatorOnKernel (u : U) : F.blockKernel →* F.blockKernel where
  toFun k := MulAut.conjNormal u k * k⁻¹
  map_one' := by simp
  map_mul' k l := by
    simp only [map_mul, mul_inv_rev]
    ac_rfl

local notation "Q" => QuotientGroup.mk' N
local notation "Z" => Subgroup.center (U ⧸ N)
local notation "K" => F.blockKernel

omit [Finite X] in
private theorem card_ker_commutatorOnKernel_le_four (u : U) (i j : Fin 8)
    (horbits : ∀ x : Fin 8, ∃ n : Fin 4,
      (F.blockPerm u ^ n.val) i = x ∨ (F.blockPerm u ^ n.val) j = x) :
    Nat.card (F.commutatorOnKernel u).ker ≤ 4 := by
  let f (k : (F.commutatorOnKernel u).ker) : ZMod 2 × ZMod 2 :=
    (F.displacement k.val.val i, F.displacement k.val.val j)
  have hf : Function.Injective f := by
    intro k l h
    apply Subtype.ext
    apply F.eq_of_displacement_eq
    have fixed (a : (F.commutatorOnKernel u).ker) (n : ℕ) (y : Fin 8) :
        F.displacement a.val.val ((F.blockPerm u ^ n) y) = F.displacement a.val.val y := by
      have hzero : MulAut.conjNormal u a.val * a.val⁻¹ = 1 := a.property
      have hc : u * a.val.val * u⁻¹ = a.val.val :=
        congrArg Subtype.val (mul_inv_eq_one.mp hzero)
      have hcomm : Commute u a.val.val := by
        change u * a.val.val = a.val.val * u
        calc
          _ = (u * a.val.val * u⁻¹) * u := by group
          _ = _ := by rw [hc]
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, F.displacement_apply_blockPerm_of_commute u a.val hcomm, ih]
    funext x
    obtain ⟨n, hn⟩ := horbits x
    rcases hn with hxi | hxj
    · rw [← hxi, fixed k, fixed l]
      exact congrArg Prod.fst h
    · rw [← hxj, fixed k, fixed l]
      exact congrArg (fun z : ZMod 2 × ZMod 2 => z.2) h
  simpa [Nat.card_prod] using Nat.card_le_card_of_injective f hf

private theorem card_center_map_blockKernel_le_four (hU : IsPGroup 2 U)
    [MulAction.IsPretransitive F.blockPerm.range (Fin 8)]
    (hnon : ∃ u : U, F.blockPerm u * F.blockPerm u ≠ 1) :
    let q := (Q).comp (K).subtype
    Nat.card (((Z).comap q).map q) ≤ 4 := by
  intro q
  let S := (Z).comap q
  let A := q.ker
  have hAS : A ≤ S := by
    intro k hk
    change q k ∈ Z
    rw [MonoidHom.mem_ker.mp hk]
    exact (Z).one_mem
  have hP := hU.of_surjective F.blockPerm.rangeRestrict F.blockPerm.rangeRestrict_surjective
  obtain ⟨u, hu⟩ := hnon
  have htop : ∃ g : F.blockPerm.range, g * g ≠ 1 :=
    ⟨F.blockPerm.rangeRestrict u, fun h => hu (congrArg Subtype.val h)⟩
  obtain ⟨g, _, i, j, hij⟩ := TreeSylowEight.exists_two_four_cycles _ hP htop
  obtain ⟨v, hv⟩ := g.property
  let c := F.commutatorOnKernel v
  have hc : Nat.card c.ker ≤ 4 := by
    apply F.card_ker_commutatorOnKernel_le_four v i j
    rwa [hv]
  let cS := c.comp S.subtype
  have hS : Nat.card S ≤ 4 * Nat.card A := by
    rw [← Subgroup.card_ker_mul_card_range cS]
    apply Nat.mul_le_mul
    · exact Nat.card_le_card_of_injective (fun k : cS.ker => (⟨k.val.val, k.property⟩ : c.ker))
        (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : c.ker => x.val) h))) |>.trans hc
    · apply Subgroup.card_le_of_le
      rintro _ ⟨k, rfl⟩
      change Q ((MulAut.conjNormal v k.val * k.val⁻¹).val) = 1
      have hk : Q k.val.val ∈ Z := k.property
      change Q (v * k.val.val * v⁻¹ * k.val.val⁻¹) = 1
      simp only [map_mul, map_inv, Subgroup.mem_center_iff.mp hk (Q v)]
      group
  have hcard := Subgroup.card_ker_mul_card_range (q.comp S.subtype)
  have hker : Nat.card (q.comp S.subtype).ker = Nat.card A :=
    Nat.card_congr
      { toFun := fun k => ⟨k.val.val, k.property⟩
        invFun := fun k => ⟨⟨k.val, hAS k.property⟩, k.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hrange : (q.comp S.subtype).range = S.map q := by
    ext x
    exact ⟨fun ⟨k, hk⟩ => ⟨k.val, k.property, hk⟩, fun ⟨k, hk, he⟩ => ⟨⟨k, hk⟩, he⟩⟩
  rw [hker, hrange] at hcard
  rw [← hcard, mul_comm (Nat.card A)] at hS
  exact Nat.le_of_mul_le_mul_right hS Nat.card_pos

/-- Over a transitive binary block group of degree eight with a noninvolution, the
centre of the quotient by a normal subgroup is at most four times the centre of its
image modulo the block kernel. -/
theorem card_center_quotient_le_four_mul_card_center_blockSection (hU : IsPGroup 2 U)
    [MulAction.IsPretransitive F.blockPerm.range (Fin 8)]
    (hnon : ∃ u : U, F.blockPerm u * F.blockPerm u ≠ 1) :
    Nat.card Z ≤ 4 * Nat.card (Subgroup.center (U ⧸ (K ⊔ N))) := by
  let q := (Q).comp (K).subtype
  let S := ((Z).comap q).map q
  have hle : N ≤ (K ⊔ N).comap (MonoidHom.id U) := by
    simpa only [Subgroup.comap_id] using (show N ≤ K ⊔ N from le_sup_right)
  let p := QuotientGroup.map N (K ⊔ N) (MonoidHom.id U) hle
  have hp : Function.Surjective p := QuotientGroup.map_surjective_of_surjective N (K ⊔ N)
    (MonoidHom.id U) (QuotientGroup.mk'_surjective (K ⊔ N)) hle
  have hpZ : (Z).map p ≤ Subgroup.center (U ⧸ (K ⊔ N)) := Subgroup.map_center_le_center hp
  let z := p.comp (Z).subtype
  have hker : Nat.card z.ker ≤ Nat.card S := by
    let f (a : z.ker) : S := ⟨a.val.val, by
      obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective N a.val.val
      have hq : p (Q u) = 1 := hu ▸ a.property
      have hmem : u ∈ K ⊔ N := (QuotientGroup.eq_one_iff u).mp hq
      obtain ⟨k, hk, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hmem
      have hn1 : Q n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
      have he : Q k = a.val.val := by
        rwa [map_mul, hn1, mul_one] at hu
      have hcent : q ⟨k, hk⟩ ∈ Z := by
        change Q k ∈ Z
        rw [he]
        exact a.val.property
      exact ⟨⟨k, hk⟩, hcent, he⟩⟩
    exact Nat.card_le_card_of_injective f
      (fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun x : S => x.val) he)))
  have hzr : z.range ≤ Subgroup.center (U ⧸ (K ⊔ N)) := by
    rintro _ ⟨x, rfl⟩
    exact hpZ ⟨x.val, x.property, rfl⟩
  rw [← Subgroup.card_ker_mul_card_range z]
  exact Nat.mul_le_mul (hker.trans (F.card_center_map_blockKernel_le_four N hU hnon))
    (Subgroup.card_le_of_le hzr)

/-- If the preimage of the quotient centre lies in the block kernel under the
eight-block hypotheses, the quotient centre has order at most four. -/
theorem card_center_quotient_le_four_of_preimage_le_blockKernel (hU : IsPGroup 2 U)
    [MulAction.IsPretransitive F.blockPerm.range (Fin 8)]
    (hnon : ∃ u : U, F.blockPerm u * F.blockPerm u ≠ 1)
    (hZ : (Z).comap Q ≤ K) : Nat.card Z ≤ 4 := by
  let q := (Q).comp (K).subtype
  have he : Z = ((Z).comap q).map q := by
    ext x
    constructor
    · intro hx
      obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective N x
      exact ⟨⟨u, hZ hx⟩, hx, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact hu
  rw [he]
  exact F.card_center_map_blockKernel_le_four N hU hnon

end EightBlocks

end Erdos1162.CyclicBlockCoordinates
