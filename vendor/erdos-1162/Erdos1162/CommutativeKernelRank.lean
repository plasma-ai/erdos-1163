module

public import Erdos1162.NormalGenerationNumber
public import Erdos1162.PrimeRankExtension
import Mathlib.Tactic.Group

/-!
# Rank of an extension with commutative kernel

For a homomorphism `f` from a finite group `G` with commutative kernel,
`rank_le_normalGen_ker_add_rank_range` gives
`rank G ≤ normalGenerationNumber (ker f) + rank (range f)`. Normal generators of the kernel together
with lifts of generators of the image generate `G`.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

/-- An abelian kernel can be generated normally using conjugations by lifts
of generators of the quotient. This turns normal generators of the kernel
into ordinary generators of the extension. -/
theorem rank_le_normalGen_ker_add_rank_range {G Q : Type*} [Group G] [Finite G] [Group Q]
    (f : G →* Q) [IsMulCommutative f.ker] :
    Group.rank G ≤ normalGenerationNumber f.ker + Group.rank f.range := by
  classical
  obtain ⟨s,hs_mem,hsgen,hs⟩ := exists_finset_card_eq_normalGenerationNumber f.ker
  obtain ⟨t,ht,htgen⟩ := Group.rank_spec f.range
  choose lift hlift using f.rangeRestrict_surjective
  let T : Finset G := t.image lift
  let H : Subgroup G := Subgroup.closure (↑(s ∪ T) : Set G)
  have hT : T.image f.rangeRestrict = t := by
    simp only [T,Finset.image_image,Function.comp_def,hlift,Finset.image_id']
  have himage : H.map f.rangeRestrict = ⊤ := by
    have hmap : (Subgroup.closure (T : Set G)).map f.rangeRestrict = ⊤ := by
      rw [MonoidHom.map_closure, ← Finset.coe_image, hT, htgen]
    apply top_unique
    rw [← hmap]
    exact Subgroup.map_mono (Subgroup.closure_mono (fun _ hx => Finset.mem_union.mpr (Or.inr hx)))
  have hker : f.ker ≤ H := by
    rw [← hsgen]
    apply (Subgroup.closure_le _).mpr
    intro z hz
    obtain ⟨a,ha,hz'⟩ := Group.mem_conjugatesOfSet_iff.mp hz
    obtain ⟨g,rfl⟩ := isConj_iff.mp hz'
    have hmem : f.rangeRestrict g ∈ H.map f.rangeRestrict := by rw [himage]; exact Subgroup.mem_top _
    obtain ⟨l,hl,hfl'⟩ := hmem
    have hfl : f l = f g := congrArg Subtype.val hfl'
    let y : f.ker := ⟨l⁻¹*g,by simp [MonoidHom.mem_ker,hfl]⟩
    have hgy : l*y.val = g := by simp [y]
    let a' : f.ker := ⟨a,hs_mem ha⟩
    have hc : y.val*a = a*y.val :=
      congrArg Subtype.val (IsMulCommutative.is_comm.comm y a')
    have ha' : a ∈ H := Subgroup.subset_closure
      (Finset.mem_union.mpr (Or.inl (show a ∈ s from ha)))
    have he : g*a*g⁻¹ = l*a*l⁻¹ := by
      calc
        _ = l*(y.val*a)*y.val⁻¹*l⁻¹ := by rw [← hgy]; group
        _ = l*a*l⁻¹ := by rw [hc]; group
    rw [he]
    exact H.mul_mem (H.mul_mem hl ha') (H.inv_mem hl)
  have hker' : f.rangeRestrict.ker ≤ H := by rwa [MonoidHom.ker_rangeRestrict]
  have hH : H = ⊤ := by rw [← Subgroup.comap_map_eq_self hker',himage,Subgroup.comap_top]
  calc
    Group.rank G ≤ (s ∪ T).card := Group.rank_le hH
    _ ≤ s.card + T.card := Finset.card_union_le s T
    _ ≤ normalGenerationNumber f.ker + Group.rank f.range := (Nat.add_le_add hs.le (Finset.card_image_le.trans_eq ht))

/-- info: 'Erdos1162.rank_le_normalGen_ker_add_rank_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rank_le_normalGen_ker_add_rank_range

end Erdos1162
