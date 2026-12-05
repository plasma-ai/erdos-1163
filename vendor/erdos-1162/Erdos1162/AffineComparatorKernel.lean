module

public import Mathlib.GroupTheory.QuotientGroup.Finite
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Data.Finset.Powerset

/-!
# Comparator kernels above a self-centralizing minimal normal subgroup

Let `V` be a nontrivial normal subgroup of `U` lying in every nontrivial normal subgroup and
containing its centralizer. For a surjection `f : G → U` and normal `B` with `V ≤ f(B)`, some
element of `B` is killed by given maps to groups smaller than `U` but not by `f`
(`exists_joint_kernel_element_of_selfCentralizing_minimal`). With `affineComparatorKernel G R` the
meet of the kernels of all maps `G → R`, `affineComparatorKernel_map_inf` gives
`f(B ⊓ affineComparatorKernel G R) = V` when `U → R` has kernel `V` and `|R| < |U|`.
-/

@[expose] public section

set_option autoImplicit false

open scoped commutatorElement

namespace Erdos1162

/-- If every nontrivial normal subgroup contains a nontrivial self-centralizing
subgroup `V`, a surjection onto `U` cannot factor through the quotient by the
joint kernel of maps to finitely many smaller groups. -/
theorem exists_joint_kernel_element_of_selfCentralizing_minimal
    {G U I : Type} [Group G] [Finite G] [Group U] [Finite U] [Finite I]
    {R : I → Type} [∀ i, Group (R i)] [∀ i, Finite (R i)]
    (V : Subgroup U) [V.Normal] (hV : V ≠ ⊥)
    (hmin : ∀ N : Subgroup U, N.Normal → N ≠ ⊥ → V ≤ N)
    (hcent : Subgroup.centralizer (V : Set U) ≤ V)
    (ρ : ∀ i, G →* R i) (hsmall : ∀ i, Nat.card (R i) < Nat.card U)
    (f : G →* U) (hf : Function.Surjective f)
    (B : Subgroup G) [B.Normal] (hVB : V ≤ B.map f) :
    ∃ g ∈ B, (∀ i, ρ i g = 1) ∧ f g ≠ 1 := by
  classical
  by_contra hnone
  let : Fintype I := Fintype.ofFinite I
  let K (s : Finset I) : Subgroup G := B ⊓ ⨅ i : {i // i ∈ s}, (ρ i.val).ker
  have hK (s : Finset I) : (K s).Normal := by
    let : (⨅ i : {i // i ∈ s}, (ρ i.val).ker).Normal :=
      Subgroup.normal_iInf_normal (fun _ => inferInstance)
    exact Subgroup.normal_inf_normal _ _
  let S := (Finset.univ : Finset (Finset I)).filter (fun s => K s ≤ f.ker)
  have hu : (Finset.univ : Finset I) ∈ S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro g hg
    apply MonoidHom.mem_ker.mpr
    by_contra hfg
    apply hnone
    refine ⟨g,hg.1,fun i => ?_,hfg⟩
    exact MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp hg.2 ⟨i,Finset.mem_univ _⟩)
  obtain ⟨s,hs,hminimal⟩ := Finset.exists_min_image S Finset.card ⟨_,hu⟩
  have hs' : K s ≤ f.ker := (Finset.mem_filter.mp hs).2
  have hpos : s.Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    obtain ⟨v,hv1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hV
    obtain ⟨g,hgB,hg⟩ := hVB v.property
    have hk : g ∈ K s := by
      refine ⟨hgB,Subgroup.mem_iInf.mpr ?_⟩
      intro i
      exact False.elim (by simpa only [he,Finset.notMem_empty] using i.property)
    exact hv1 (Subtype.ext (hg.symm.trans (MonoidHom.mem_ker.mp (hs' hk))))
  obtain ⟨i,hi⟩ := hpos
  let L := K (s.erase i)
  have hL : L.Normal := hK _
  have hnot : ¬ L ≤ f.ker := by
    intro h
    have hl : s.erase i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    exact (not_lt_of_ge (hminimal _ hl)) (Finset.card_erase_lt_of_mem hi)
  have hN : L.map f ≠ ⊥ := by
    intro hb
    apply hnot
    intro g hg
    exact Subgroup.mem_bot.mp (hb ▸ Subgroup.mem_map_of_mem f hg)
  have hVL : V ≤ L.map f := hmin _ (hL.map f hf) hN
  have hmeet : L ⊓ (ρ i).ker ≤ f.ker := by
    intro g hg
    apply hs'
    refine ⟨hg.1.1,Subgroup.mem_iInf.mpr ?_⟩
    intro j
    by_cases hj : j.val = i
    · rw [hj]
      exact hg.2
    · exact Subgroup.mem_iInf.mp hg.1.2 ⟨j.val,Finset.mem_erase.mpr ⟨hj,j.property⟩⟩
  have hcoord : (ρ i).ker ≤ V.comap f := by
    intro g hg
    apply hcent
    apply Subgroup.mem_centralizer_iff_commutator_eq_one'.mpr
    intro v hv
    obtain ⟨a,ha,rfl⟩ := hVL hv
    rw [← map_commutatorElement]
    apply MonoidHom.mem_ker.mp
    apply hmeet
    constructor
    · rw [commutatorElement_def]
      exact L.mul_mem (hL.conj_mem a ha g) (L.inv_mem ha)
    · change ⁅g,a⁆ ∈ (ρ i).ker
      rw [MonoidHom.mem_ker,map_commutatorElement,MonoidHom.mem_ker.mp hg,commutatorElement_def]
      simp
  let A := L ⊓ V.comap f
  let Q := G ⧸ (ρ i).ker
  let q : Q →* U ⧸ V := QuotientGroup.lift (ρ i).ker ((QuotientGroup.mk' V).comp f)
    (fun _ hg => (QuotientGroup.eq_one_iff _).mpr (hcoord hg))
  have hq : Function.Surjective q := by
    intro v
    obtain ⟨g,hg⟩ := ((QuotientGroup.mk'_surjective V).comp hf) v
    exact ⟨QuotientGroup.mk' _ g,hg⟩
  let a : A →* V := (f.comp A.subtype).codRestrict V (fun g => g.property.2)
  have ha : Function.Surjective a := by
    intro v
    obtain ⟨g,hg,he⟩ := hVL v.property
    exact ⟨⟨g,hg,show f g ∈ V from he ▸ v.property⟩,Subtype.ext he⟩
  let b : A →* q.ker :=
    ((QuotientGroup.mk' (ρ i).ker).comp A.subtype).codRestrict q.ker (fun g =>
      MonoidHom.mem_ker.mpr ((QuotientGroup.eq_one_iff _).mpr g.property.2))
  have hb : b.ker ≤ a.ker := by
    intro g hg
    have hgb : (QuotientGroup.mk' (ρ i).ker) g.val = 1 :=
      congrArg Subtype.val (MonoidHom.mem_ker.mp hg)
    have hgρ : g.val ∈ (ρ i).ker := (QuotientGroup.eq_one_iff _).mp hgb
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    exact MonoidHom.mem_ker.mp (hmeet ⟨g.property.1,hgρ⟩)
  let a' := QuotientGroup.lift b.ker a (fun g hg => MonoidHom.mem_ker.mp (hb hg))
  have ha' : Function.Surjective a' := by
    intro v
    obtain ⟨g,rfl⟩ := ha v
    exact ⟨QuotientGroup.mk' _ g,rfl⟩
  have hVcard : Nat.card V ≤ Nat.card q.ker :=
    (Nat.card_le_card_of_surjective a' ha').trans
      (Nat.card_le_card_of_injective _ (QuotientGroup.kerLift_injective b))
  have hUQ : Nat.card U ≤ Nat.card Q := by
    change Nat.card U ≤ Nat.card (G ⧸ (ρ i).ker)
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup V,
      Subgroup.card_eq_card_quotient_mul_card_subgroup q.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective q hq).toEquiv]
    exact Nat.mul_le_mul_left _ hVcard
  have hQR : Nat.card Q ≤ Nat.card (R i) :=
    Nat.card_le_card_of_injective _ (QuotientGroup.kerLift_injective (ρ i))
  exact (not_le_of_gt (hsmall i)) (hUQ.trans hQR)

/-- The denominator common to the maps from `G` into the fixed comparator. -/
def affineComparatorKernel (G R : Type) [Group G] [Group R] : Subgroup G :=
  ⨅ ρ : G →* R, ρ.ker

/-- A normal subgroup whose image contains the minimal normal subgroup
still maps onto it after intersecting with the common comparator kernel. -/
theorem affineComparatorKernel_map_inf {G U R : Type} [Group G] [Finite G]
    [Group U] [Finite U] [Group R] [Finite R]
    (V : Subgroup U) [V.Normal] (hV : V ≠ ⊥)
    (hmin : ∀ N : Subgroup U, N.Normal → N ≠ ⊥ → V ≤ N)
    (hcent : Subgroup.centralizer (V : Set U) ≤ V)
    (π : U →* R) (hπ : π.ker = V) (hsmall : Nat.card R < Nat.card U)
    (f : G →* U) (hf : Function.Surjective f)
    (B : Subgroup G) [B.Normal] (hVB : V ≤ B.map f) :
    (B ⊓ affineComparatorKernel G R).map f = V := by
  let F := affineComparatorKernel G R
  let : F.Normal := Subgroup.normal_iInf_normal (fun _ => inferInstance)
  let : Finite (G →* R) := Finite.of_injective
    (fun a : G →* R => (a : G → R)) DFunLike.coe_injective
  apply le_antisymm
  · rintro _ ⟨g,hg,rfl⟩
    rw [← hπ]
    exact Subgroup.mem_iInf.mp hg.2 (π.comp f)
  · apply hmin _ ((Subgroup.normal_inf_normal B F).map f hf)
    obtain ⟨g,hgB,hg,hne⟩ := exists_joint_kernel_element_of_selfCentralizing_minimal
      V hV hmin hcent (fun ρ : G →* R => ρ) (fun _ => hsmall) f hf B hVB
    have hmem : g ∈ B ⊓ F := ⟨hgB,Subgroup.mem_iInf.mpr (fun ρ =>
      MonoidHom.mem_ker.mpr (hg ρ))⟩
    intro hb
    exact hne (Subgroup.mem_bot.mp (hb ▸ Subgroup.mem_map_of_mem f hmem))

end Erdos1162

/-- info: 'Erdos1162.affineComparatorKernel_map_inf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.affineComparatorKernel_map_inf
