module

public import Erdos1162.TwoBlockEpimorphism
public import Erdos1162.FiveCycleQuotient
import Mathlib.Tactic.FinCases

/-!
# Two-block wreath charts of transitive groups

`ActualTwoBlockWreathChart U D` embeds `U` faithfully in `D ≀ S₂`, surjectively on the top and on
both block stabilizer components. A transitive action with two translates of a minimal block admits
such a chart with `D` the induced block stabilizer action. For `r > 0`, if `M r^⌊b/r⌋` bounds the
number of epimorphisms onto `D` from every `J ≤ S_b` in every degree `b`, `epimorphisms_le` bounds
the count onto `U` by `|U|² M 2^⌊b/2⌋ r^⌊b/r⌋`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

theorem two_block_perm_eq_one_or_swap :
    ∀ p : Perm (Fin 2), p = 1 ∨ p = Equiv.swap 0 1 := by decide

private theorem two_block_perm_eq_one_of_fixed (q : Perm (Fin 2)) {i : Fin 2}
    (h : q • i = i) : q = 1 := by
  rcases two_block_perm_eq_one_or_swap q with hq | hq
  · exact hq
  · subst q
    fin_cases i <;> contradiction

/-- Faithful coordinates for an actual two-block action. The fibre component
is realized in either block stabilizer and the top swap is realized. -/
structure ActualTwoBlockWreathChart (U D : Type) [Group U] [Group D] where
  hom : U →* TwoBlockWreath D
  injective : Function.Injective hom
  top_surjective : Function.Surjective (two_block_subgroup_top hom)
  full_component : WreathProduct.SurjectiveOnBlockStabilizers hom

noncomputable def IsMinimalBlock.actualTwoBlockWreathChart
    {w : ℕ} {U : Subgroup (Perm (Fin w))} [IsPretransitive U (Fin w)]
    {x : Fin w} {B : Set (Fin w)} (hB : IsMinimalBlock U x B)
    (ht : Nat.card (blockSystem U B) = 2) :
    ActualTwoBlockWreathChart U (inducedGroup (stabilizer U B) B) := by
  let S := hB.canonicalLabelling
  let g : Transversal U S.baseLabel := Classical.choice inferInstance
  let D := inducedGroup (stabilizer U B) B
  let I := blockSystem U B
  let eI := Finite.equivFinOfCardEq ht
  let T := inducedGroup U I
  let eQ := numberedGroupEquiv T eI
  let Q := numberedGroup T eI
  have hQ (q : T) (i : I) : eI (q • i) = eQ q • eI i :=
    (toNumberedGroup_smul q i).symm
  let b := S.imprimitiveEmbedding g
  let r := WreathProduct.relabelEquiv (MulEquiv.refl D) eQ eI hQ
  let ι : WreathProduct D Q (Fin 2) →* TwoBlockWreath D :=
    { toFun := fun a => ⟨a.left,a.right.val⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hi : Function.Injective ι := by
    intro a c h
    apply SemidirectProduct.ext
    · exact congrArg (fun z : TwoBlockWreath D => z.left) h
    · exact Subtype.ext (congrArg SemidirectProduct.right h)
  let ρ := ι.comp (r.toMonoidHom.comp b)
  have hρ (g : U) (i : Fin 2) : (ρ g).right i = eI (g • eI.symm i) := by
    have h := hQ (toInducedGroup U I g) (eI.symm i)
    rw [eI.apply_symm_apply] at h
    change eI (g • eI.symm i) = (ρ g).right i at h
    exact h.symm
  refine ⟨ρ,hi.comp (r.injective.comp (S.imprimitiveEmbedding_injective g)),?_,?_⟩
  · intro q
    rcases two_block_perm_eq_one_or_swap q with rfl | rfl
    · exact ⟨1,map_one _⟩
    obtain ⟨g,hg⟩ := exists_smul_eq U (eI.symm 0) (eI.symm 1)
    have hmove : (ρ g).right 0 = 1 := by rw [hρ,hg,eI.apply_symm_apply]
    refine ⟨g,(two_block_perm_eq_one_or_swap _).resolve_left ?_⟩
    intro he
    change (ρ g).right = 1 at he
    rw [he] at hmove
    exact (by decide : (0 : Fin 2) ≠ 1) hmove
  · intro i c
    obtain ⟨⟨a,hfix⟩,hc⟩ := S.surjectiveOnBlockStabilizers_imprimitiveEmbedding g (eI.symm i) c
    refine ⟨⟨a,?_⟩,hc⟩
    change (ρ a).right i = i
    change a • eI.symm i = eI.symm i at hfix
    rw [hρ,hfix,eI.apply_symm_apply]

namespace ActualTwoBlockWreathChart

variable {U D : Type} [Group U] [Group D] (C : ActualTwoBlockWreathChart U D)

theorem coordinate_surjective : Function.Surjective (two_block_subgroup_coordinate C.hom) := by
  intro c
  obtain ⟨⟨g,hfix⟩,hc⟩ := C.full_component 0 c
  exact ⟨⟨g,two_block_perm_eq_one_of_fixed _ hfix⟩,hc⟩

include C in
/-- The complete two-block quotient map is recovered by lifting the top
and retaining one exact component map. -/
theorem epimorphisms_le {r M : ℕ} [Finite U] [Finite D]
    (h : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))), Nat.card (TwoBlockOnto J D) ≤ M*r^(b/r))
    (b : ℕ) (J : Subgroup (Perm (Fin b))) :
    Nat.card (TwoBlockOnto J U) ≤
      (Nat.card U^Nat.card TwoBlockTop*M)*(2^(b/2)*r^(b/r)) := by
  have htop := C.top_surjective
  have hcard (b : ℕ) (J : Subgroup (Perm (Fin b))) :
      Nat.card (TwoBlockOnto J (two_block_subgroup_coordinate C.hom).range) ≤ M*r^(b/r) := by
    have heq := MonoidHom.range_eq_top.mpr C.coordinate_surjective
    rw [heq]
    let e := Subgroup.topEquiv (G := D)
    let f (x : TwoBlockOnto J (⊤ : Subgroup D)) : TwoBlockOnto J D :=
      ⟨e.toMonoidHom.comp x.val,e.surjective.comp x.property⟩
    have hf : Function.Injective f := fun _ _ hh =>
      Subtype.ext (MonoidHom.ext fun j => e.injective (DFunLike.congr_fun (congrArg Subtype.val hh) j))
    let : Finite (J →* D) :=
      Finite.of_injective (fun f : J →* D => (f : J → D)) DFunLike.coe_injective
    exact (Nat.card_le_card_of_injective f hf).trans (h b J)
  exact two_block_subgroup_epimorphism_le_general C.hom C.injective htop M r hcard b J

end ActualTwoBlockWreathChart

end Erdos1162

/-- info: 'Erdos1162.IsMinimalBlock.actualTwoBlockWreathChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.IsMinimalBlock.actualTwoBlockWreathChart
