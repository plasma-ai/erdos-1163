module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Center image of index two and the derived subgroup

For a surjection `f : G → H` from a finite group with commutative kernel, assume `f(Z(G))` has index
two in `H`. Then `center_inf_ker_card_mul_commutator_eq_of_center_map_index_two` gives
`|Z(G) ∩ ker f| · |[G,G]| = |ker f|`. An auxiliary lemma gives `[G,G] = [G,L]` for any index-two
normal subgroup `L` of `G`.
-/

public section

set_option autoImplicit false
open scoped commutatorElement

namespace Erdos1162

private theorem commutator_eq_top_commutator_of_index_two {G : Type*} [Group G]
    (L : Subgroup G) [L.Normal] (hidx : L.index = 2) :
    commutator G = ⁅(⊤ : Subgroup G), L⁆ := by
  let D : Subgroup G := ⁅(⊤ : Subgroup G), L⁆
  have hDL : D ≤ L := Subgroup.commutator_le_right _ _
  let q := QuotientGroup.mk' D
  let r := QuotientGroup.map D L (MonoidHom.id G) (by simpa only [Subgroup.comap_id] using hDL)
  have hcentral : r.ker ≤ Subgroup.center (G ⧸ D) := by
    rw [show r.ker = L.map q by simp only [r, q, QuotientGroup.ker_map, Subgroup.comap_id]]
    rintro _ ⟨l, hl, rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective D y
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) hl)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsCyclic (G ⧸ L) := isCyclic_of_prime_card hidx
  let : IsMulCommutative (G ⧸ D) := r.isMulCommutative_of_isCyclic_of_ker_le_center hcentral
  apply le_antisymm _ (Subgroup.commutator_mono le_rfl le_top)
  change commutator G ≤ D
  simpa only [q, QuotientGroup.ker_mk'] using Abelianization.commutator_subset_ker q

/-- When the image of the center has index two, commutation with a single
outside lift maps the abelian kernel onto the derived group. Its own kernel
is the part of the original center in the abelian kernel. -/
theorem center_inf_ker_card_mul_commutator_eq_of_center_map_index_two
    {G H : Type*} [Group G] [Finite G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) [IsMulCommutative f.ker]
    (hidx : ((Subgroup.center G).map f).index = 2) :
    Nat.card (Subgroup.center G ⊓ f.ker : Subgroup G) * Nat.card (commutator G) =
      Nat.card f.ker := by
  let Z := Subgroup.center G
  let K := f.ker
  let L := (Z.map f).comap f
  let : (Z.map f).Normal := Subgroup.Normal.map inferInstance f hf
  let : L.Normal := Subgroup.Normal.comap inferInstance f
  have hLidx : L.index = 2 := (Subgroup.index_comap_of_surjective (Z.map f) hf).trans hidx
  obtain ⟨u, _, hu⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp hLidx
  let x := u⁻¹
  have hcases (a : G) : a ∈ L ∨ ∃ b ∈ L, a = b * x := by
    rcases hu a with h | h
    · exact Or.inr ⟨a * u, h, (mul_inv_cancel_right a u).symm⟩
    · exact Or.inl h
  have hKL : K ≤ L := by
    intro k hk
    change f k ∈ Z.map f
    rw [show f k = 1 from hk]
    exact (Z.map f).one_mem
  have hfactor (a : G) (ha : a ∈ L) : ∃ z ∈ Z, ∃ k ∈ K, a = z * k := by
    obtain ⟨z, hz, he⟩ := ha
    refine ⟨z, hz, z⁻¹ * a, ?_, (mul_inv_cancel_left z a).symm⟩
    change f (z⁻¹ * a) = 1
    rw [map_mul, map_inv, he, inv_mul_cancel]
  have hKcomm {a b : G} (ha : a ∈ K) (hb : b ∈ K) : Commute a b :=
    congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : K) ⟨b, hb⟩)
  have hKLcomm {a b : G} (ha : a ∈ K) (hb : b ∈ L) : Commute a b := by
    obtain ⟨z, hz, k, hk, rfl⟩ := hfactor b hb
    exact (show Commute a z from Subgroup.mem_center_iff.mp hz a).mul_right (hKcomm ha hk)
  have hLLcomm {a b : G} (ha : a ∈ L) (hb : b ∈ L) : Commute a b := by
    obtain ⟨z, hz, k, hk, rfl⟩ := hfactor a ha
    exact (show Commute b z from Subgroup.mem_center_iff.mp hz b).symm.mul_left (hKLcomm hk hb)
  have hδK {a : G} (ha : a ∈ K) : ⁅x, a⁆ ∈ K := by
    change f ⁅x, a⁆ = 1
    rw [map_commutatorElement, show f a = 1 from ha, commutatorElement_one_right]
  let δ : K →* G := by
    refine { toFun := fun a => ⁅x, (a : G)⁆, map_one' := ?_, map_mul' := ?_ }
    · exact commutatorElement_one_right x
    · intro a b
      change ⁅x, (a : G) * (b : G)⁆ = ⁅x, (a : G)⁆ * ⁅x, (b : G)⁆
      calc
        _ = ⁅x, (a : G)⁆ * ((a : G) * ⁅x, (b : G)⁆ * (a : G)⁻¹) := by
          rw [commutatorElement_mul_right_eq_mul_conj]
          simp only [mul_assoc]
        _ = _ := by rw [(hKcomm a.property (hδK b.property)).eq, mul_inv_cancel_right]
  have hδL (a : G) (ha : a ∈ L) : ⁅x, a⁆ ∈ δ.range := by
    obtain ⟨z, hz, k, hk, rfl⟩ := hfactor a ha
    refine ⟨⟨k, hk⟩, ?_⟩
    change ⁅x, k⁆ = ⁅x, z * k⁆
    rw [commutatorElement_mul_right_eq_mul_conj,
      commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz x), one_mul,
      (Subgroup.mem_center_iff.mp hz ⁅x, k⁆).symm, mul_inv_cancel_right]
  have hD : δ.range = commutator G := by
    apply le_antisymm
    · rintro _ ⟨k, rfl⟩
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top k.val)
    · rw [commutator_eq_top_commutator_of_index_two L hLidx, Subgroup.commutator_le]
      intro g _ l hl
      rcases hcases g with hg | ⟨a, ha, rfl⟩
      · rw [commutatorElement_eq_one_iff_commute.mpr (hLLcomm hg hl)]
        exact δ.range.one_mem
      · have hc : ⁅x, l⁆ ∈ L := Subgroup.commutator_le_right _ _
          (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) hl)
        rw [commutatorElement_mul_left_eq_conj_mul,
          commutatorElement_eq_one_iff_commute.mpr (hLLcomm ha hl), mul_one,
          (hLLcomm ha hc).eq, mul_inv_cancel_right]
        exact hδL l hl
  have hker : δ.ker = (Z ⊓ K).subgroupOf K := by
    ext k
    change ⁅x, (k : G)⁆ = 1 ↔ (k : G) ∈ Z ⊓ K
    constructor
    · intro hk
      refine ⟨Subgroup.mem_center_iff.mpr (fun g => ?_), k.property⟩
      rcases hcases g with hg | ⟨a, ha, rfl⟩
      · exact (hKLcomm k.property hg).symm.eq
      · exact ((hKLcomm k.property ha).symm.mul_left
          (commutatorElement_eq_one_iff_commute.mp hk)).eq
    · intro hk
      exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hk.1 x)
  have hcard := Subgroup.card_ker_mul_card_range δ
  rw [hker, hD, Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv] at hcard
  exact hcard

end Erdos1162
