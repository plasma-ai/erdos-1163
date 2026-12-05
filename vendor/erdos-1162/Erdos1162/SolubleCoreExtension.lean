module

public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.Rank
import Mathlib.Data.SetLike.Fintype
import Mathlib.Order.Preorder.Finite

/-!
# Soluble cores and generators through a quotient

Every surjection `q : G → Q` from a finite group restricts to a subgroup `E` still mapping onto `Q`
with kernel in the Frattini subgroup of `E`, hence with soluble kernel. Soluble subgroups of `Q`
lift to soluble subgroups of `G` (`exists_soluble_lift`). If a soluble subgroup and a set `A`
generate `Q`, then a soluble subgroup and at most `|A| + rk(ker q)` additional elements generate
`G`, with at most `|A|` additional elements when `ker q` is abelian.
-/

public section

set_option autoImplicit false

namespace Erdos1162

/-- A subgroup minimal among the preimages mapping onto a quotient has its restricted
kernel inside its Frattini subgroup. -/
theorem exists_frattini_kernel_supplement {G Q : Type*} [Group G] [Group Q] [Finite G]
    (q : G →* Q) (hq : Function.Surjective q) :
    ∃ E : Subgroup G, Function.Surjective (q.comp E.subtype) ∧
      (q.comp E.subtype).ker ≤ frattini E := by
  let S : Set (Subgroup G) := {K | K.map q = ⊤}
  obtain ⟨E, hE, hmin⟩ := S.toFinite.exists_minimal
    (show S.Nonempty from ⟨⊤, Subgroup.map_top_of_surjective q hq⟩)
  have hsur : Function.Surjective (q.comp E.subtype) := by
    refine MonoidHom.range_eq_top.mp ?_
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    exact hE
  refine ⟨E, hsur, ?_⟩
  simp only [frattini, Order.radical, le_iInf_iff]
  intro M hM
  have hproper : M ⊔ (q.comp E.subtype).ker ≠ ⊤ := by
    intro heq
    have hmap := congrArg (Subgroup.map (q.comp E.subtype)) heq
    have hk : (q.comp E.subtype).ker.map (q.comp E.subtype) = ⊥ :=
      (Subgroup.map_eq_bot_iff _).mpr le_rfl
    rw [Subgroup.map_sup, hk, sup_bot_eq,
      Subgroup.map_top_of_surjective _ hsur] at hmap
    have hEM : E ≤ M.map E.subtype := hmin
      (show M.map E.subtype ∈ S by change (M.map E.subtype).map q = ⊤; rwa [Subgroup.map_map])
      (Subgroup.map_subtype_le M)
    have hMT : M = ⊤ := by
      apply Subgroup.map_injective E.subtype_injective
      rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
      exact le_antisymm (Subgroup.map_subtype_le M) hEM
    exact hM.ne_top hMT
  exact le_sup_right.trans ((isCoatom_iff_ge_of_le.mp hM).2 _ hproper le_sup_left)

/-- Every finite-group quotient is the image of a subgroup whose kernel is soluble. -/
theorem exists_solvable_kernel_supplement {G Q : Type*} [Group G] [Group Q] [Finite G]
    (q : G →* Q) (hq : Function.Surjective q) :
    ∃ E : Subgroup G, Function.Surjective (q.comp E.subtype) ∧
      Group.IsSolvable (q.comp E.subtype).ker := by
  obtain ⟨E, hs, hk⟩ := exists_frattini_kernel_supplement q hq
  let : Group.IsNilpotent (frattini E) := frattini_nilpotent (G := E)
  exact ⟨E, hs, Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hk)⟩



variable {G Q : Type*} [Group G] [Group Q] [Finite G]

omit [Finite G] in
private theorem eq_top_of_map_eq_top_of_ker_le (π : G →* Q) {J : Subgroup G}
    (hmap : J.map π = ⊤) (hker : π.ker ≤ J) : J = ⊤ := by
  apply top_unique
  intro g _
  have hg : π g ∈ J.map π := by simp only [hmap,Subgroup.mem_top]
  obtain ⟨j,hj,he⟩ := Subgroup.mem_map.mp hg
  have h : j⁻¹*g ∈ π.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,he,inv_mul_cancel]
  simpa only [mul_inv_cancel_left] using J.mul_mem hj (hker h)

/-- Soluble subgroups of an image lift to soluble subgroups of a finite source.
The preimage contains a supplement whose restricted kernel is soluble. -/
theorem exists_soluble_lift (π : G →* Q) (hπ : Function.Surjective π)
    (S : Subgroup Q) [Group.IsSolvable S] : ∃ T : Subgroup G, Group.IsSolvable T ∧ T.map π = S := by
  let P := S.comap π
  let f : P →* S := (π.comp P.subtype).codRestrict S fun x => x.property
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨g,hg⟩ := hπ x.val
    refine ⟨⟨g,?_⟩,Subtype.ext hg⟩
    change π g ∈ S
    rw [hg]
    exact x.property
  obtain ⟨E,hE,hker⟩ := Erdos1162.exists_solvable_kernel_supplement f hf
  let : Group.IsSolvable (f.comp E.subtype).ker := hker
  let fE := f.comp E.subtype
  let : Group.IsSolvable E := Group.isSolvable_of_ker_le_range fE.ker.subtype fE (by rw [Subgroup.range_subtype])
  let T := E.map P.subtype
  have hT : Group.IsSolvable T :=
    Group.isSolvable_of_surjective
      (f := (E.equivMapOfInjective P.subtype Subtype.val_injective).toMonoidHom)
      (E.equivMapOfInjective P.subtype Subtype.val_injective).surjective
  refine ⟨T,hT,?_⟩
  ext x
  constructor
  · rintro ⟨g,⟨u,hu,rfl⟩,rfl⟩
    exact u.property
  · intro hx
    obtain ⟨u,hu⟩ := hE ⟨x,hx⟩
    exact ⟨u.val.val,⟨u.val,u.property,rfl⟩,congrArg Subtype.val hu⟩

/-- Add generators for the literal kernel to the chosen quotient lifts. -/
theorem soluble_core_extension_of_kernel_rank (π : G →* Q) (hπ : Function.Surjective π)
    (S : Subgroup Q) [Group.IsSolvable S] (A : Finset Q)
    (hgen : Subgroup.closure ((A : Set Q) ∪ S) = ⊤) :
    ∃ (T : Subgroup G) (B : Finset G), Group.IsSolvable T ∧
      B.card ≤ A.card + Group.rank π.ker ∧ Subgroup.closure ((B : Set G) ∪ T) = ⊤ := by
  classical
  obtain ⟨T,hT,hmap⟩ := exists_soluble_lift π hπ S
  obtain ⟨M,hM,hMgen⟩ := Group.rank_spec (G := π.ker)
  let lift (x : Q) := (hπ x).choose
  let B := A.image lift ∪ M.image Subtype.val
  let J := Subgroup.closure ((B : Set G) ∪ T)
  refine ⟨T,B,hT,?_ ,?_⟩
  · calc
      B.card ≤ (A.image lift).card + (M.image Subtype.val).card := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add Finset.card_image_le (Finset.card_image_le.trans_eq hM)
  change J = ⊤
  apply eq_top_of_map_eq_top_of_ker_le π
  · apply top_unique
    rw [← hgen,Subgroup.closure_le]
    rintro x (hx | hx)
    · refine ⟨lift x,Subgroup.subset_closure (Or.inl ?_),(hπ x).choose_spec⟩
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem lift hx)
    · rw [← hmap] at hx
      exact Subgroup.map_mono (fun g hg => Subgroup.subset_closure (Or.inr hg)) hx
  · have hJ : Subgroup.closure (M : Set π.ker) ≤ J.comap π.ker.subtype :=
      (Subgroup.closure_le (J.comap π.ker.subtype)).mpr fun x hx =>
        Subgroup.subset_closure (Or.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
    rw [hMgen] at hJ
    intro g hg
    exact hJ (Subgroup.mem_top ⟨g,hg⟩)

omit [Finite G] in
open scoped IsMulCommutative in
/-- An abelian kernel can be retained inside the soluble core without
paying for any additional generators. -/
theorem soluble_core_extension_of_commutative_kernel (π : G →* Q) (hπ : Function.Surjective π)
    [IsMulCommutative π.ker] (S : Subgroup Q) [Group.IsSolvable S] (A : Finset Q)
    (hgen : Subgroup.closure ((A : Set Q) ∪ S) = ⊤) :
    ∃ (T : Subgroup G) (B : Finset G), Group.IsSolvable T ∧ B.card ≤ A.card ∧
      Subgroup.closure ((B : Set G) ∪ T) = ⊤ := by
  classical
  let T := S.comap π
  let f : T →* S := (π.comp T.subtype).codRestrict S fun x => x.property
  let e (g : f.ker) : π.ker :=
    ⟨g.val.val,congrArg Subtype.val g.property⟩
  let i : f.ker →* π.ker := ⟨⟨e,rfl⟩,fun _ _ => rfl⟩
  let : Group.IsSolvable f.ker := Group.isSolvable_of_isSolvable_injective (f := i)
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun u : π.ker => (u : G)) h)))
  let : Group.IsSolvable T := Group.isSolvable_of_ker_le_range f.ker.subtype f (by rw [Subgroup.range_subtype])
  let lift (x : Q) := (hπ x).choose
  let B := A.image lift
  let J := Subgroup.closure ((B : Set G) ∪ T)
  refine ⟨T,B,inferInstance,Finset.card_image_le,?_⟩
  change J = ⊤
  apply eq_top_of_map_eq_top_of_ker_le π
  · apply top_unique
    rw [← hgen,Subgroup.closure_le]
    rintro x (hx | hx)
    · exact ⟨lift x,Subgroup.subset_closure (Or.inl (Finset.mem_image_of_mem _ hx)),
        (hπ x).choose_spec⟩
    · have hT : lift x ∈ T := by
        change π ((hπ x).choose) ∈ S
        rwa [(hπ x).choose_spec]
      exact ⟨lift x,Subgroup.subset_closure (Or.inr hT),(hπ x).choose_spec⟩
  · intro g hg
    exact Subgroup.subset_closure (Or.inr (show π g ∈ S from hg.symm ▸ S.one_mem))

end Erdos1162

/-- info: 'Erdos1162.soluble_core_extension_of_kernel_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.soluble_core_extension_of_kernel_rank

/-- info: 'Erdos1162.soluble_core_extension_of_commutative_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.soluble_core_extension_of_commutative_kernel
