module

public import Erdos1162.QuartetTernaryChart
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Mixed signs in a transitive action on three blocks

For a homomorphism `ρ` to a signed wreath product, `HasMixedTernarySigns ρ` means that some image
element has identity top component and different signs at two blocks. If the top image acts
transitively on three blocks `I`, `mixed_ternary_sign_submodule_eq_top` shows that mixed signs force
every nonzero invariant subspace of `I → ZMod 3` to be the whole space. If the top group acts
faithfully on `I`, `ternary_sign_wreath_eq_one_of_coordinate_action` shows that an element acting
trivially on all coordinate vectors has trivial image under `ρ`.
-/

public section

set_option autoImplicit false

open MulAction
open scoped BigOperators

namespace Erdos1162

open WreathProduct

variable {R Q I : Type*} [Group R] [Group Q] [MulAction Q I]
  (ρ : R →* WreathProduct ℤˣ Q I)

/-- Some element fixing the blocks has distinct signs on two of them. -/
def HasMixedTernarySigns : Prop :=
  ∃ g : R, (ρ g).right = 1 ∧ ∃ i j : I, (ρ g).left i ≠ (ρ g).left j

private theorem finThree_bool_exception : ∀ f : Fin 3 → Bool,
    (∃ i j, f i ≠ f j) → ∃ i, ∀ j, j ≠ i → f i ≠ f j := by decide

private theorem scalar_eq_one_or_neg_one (u : ℤˣ) :
    (quartetTernaryScalar u).val = 1 ∨ (quartetTernaryScalar u).val = -1 := by
  rcases Int.units_eq_one_or u with h | h
  · exact Or.inl (h ▸ rfl)
  · exact Or.inr (h ▸ rfl)

private theorem ternary_scalar_injective : Function.Injective (fun u : ℤˣ => (quartetTernaryScalar u).val) := by
  intro u v he
  rcases Int.units_eq_one_or u with hu | hu <;> rcases Int.units_eq_one_or v with hv | hv
  · exact hu.trans hv.symm
  · rw [hu,hv] at he
    exact ((by decide : (1 : ZMod 3) ≠ -1) he).elim
  · rw [hu,hv] at he
    exact ((by decide : (-1 : ZMod 3) ≠ 1) he).elim
  · exact hu.trans hv.symm

private theorem ternaryScalar_square (u : ℤˣ) :
    (quartetTernaryScalar u).val*(quartetTernaryScalar u).val = 1 := by
  rcases scalar_eq_one_or_neg_one u with h | h <;> rw [h] <;> simp

private theorem ternaryScalar_mul_of_ne {u v : ℤˣ} (h : u ≠ v) :
    (quartetTernaryScalar u).val*(quartetTernaryScalar v).val = -1 := by
  rcases scalar_eq_one_or_neg_one u with hu | hu <;> rcases scalar_eq_one_or_neg_one v with hv | hv
  · exact (h (ternary_scalar_injective (hu.trans hv.symm))).elim
  · simp [hu,hv]
  · simp [hu,hv]
  · exact (h (ternary_scalar_injective (hu.trans hv.symm))).elim

private theorem exists_ternary_exception [Finite I] (hI : Nat.card I = 3)
    (s : I → ℤˣ) (hmix : ∃ i j, s i ≠ s j) : ∃ i, ∀ j, j ≠ i → s i ≠ s j := by
  classical
  let e : I ≃ Fin 3 := Finite.equivFinOfCardEq hI
  let b (i : Fin 3) := decide (s (e.symm i) = 1)
  have hb (i j : Fin 3) : b i = b j ↔ s (e.symm i) = s (e.symm j) := by
    rcases Int.units_eq_one_or (s (e.symm i)) with hi | hi <;>
      rcases Int.units_eq_one_or (s (e.symm j)) with hj | hj <;>
      simp [b,hi,hj,show (-1 : ℤˣ) ≠ 1 by decide,show (1 : ℤˣ) ≠ -1 by decide]
  obtain ⟨i,j,hij⟩ := hmix
  have hne : b (e i) ≠ b (e j) := fun h => hij (by simpa only [e.symm_apply_apply] using (hb _ _).mp h)
  obtain ⟨k,hk⟩ := finThree_bool_exception b ⟨e i,e j,hne⟩
  refine ⟨e.symm k,fun t ht he => hk (e t) (fun h => ht (e.injective (h.trans (e.apply_symm_apply k).symm))) ?_⟩
  apply (hb _ _).mpr
  simpa only [e.symm_apply_apply] using he

/-- A mixed sign on three transitive blocks forces every nonzero invariant
ternary coordinate subspace to be the entire coordinate space. -/
theorem mixed_ternary_sign_submodule_eq_top [Fintype I] (hI : Nat.card I = 3)
    (htrans : ∀ i j : I, ∃ g : R, (ρ g).right • i = j) (hmix : HasMixedTernarySigns ρ)
    (S : Submodule (ZMod 3) (I → ZMod 3))
    (hS : ∀ (g : R) (v : I → ZMod 3), v ∈ S →
      wreathCoordinateRepresentation ρ quartetTernaryRepresentation g v ∈ S)
    (v : I → ZMod 3) (hv : v ∈ S) (hvne : v ≠ 0) : S = ⊤ := by
  classical
  let θ := wreathCoordinateRepresentation ρ quartetTernaryRepresentation
  obtain ⟨g,hg,hgdiff⟩ := hmix
  obtain ⟨i,hi⟩ := exists_ternary_exception hI (ρ g).left hgdiff
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    exact hvne (funext fun j => not_not.mp (fun hj => h ⟨j,hj⟩))
  obtain ⟨a,ha⟩ := htrans j i
  let w := θ a v
  have hw : w ∈ S := hS a v hv
  have hwne : w i ≠ 0 := by
    have hsrc : (ρ a).right⁻¹ • i = j := by rw [← ha,inv_smul_smul]
    change ((quartetTernaryScalar ((ρ a).left i)).val * v ((ρ a).right⁻¹ • i)) ≠ 0
    rw [hsrc]
    exact mul_ne_zero (Units.ne_zero _) hj
  let c := (quartetTernaryScalar ((ρ g).left i)).val
  have hproj : Pi.single i ((2 : ZMod 3)*w i) ∈ S := by
    have he : w+c • θ g w = Pi.single i ((2 : ZMod 3)*w i) := by
      funext t
      have hcoord : θ g w t = (quartetTernaryScalar ((ρ g).left t)).val*w t := by
        change quartetTernaryRepresentation ((ρ g).left t) (w ((ρ g).right⁻¹ • t)) = _
        rw [hg,inv_one,one_smul,quartetTernaryRepresentation_apply]
      change w t+c*(θ g w t) = (Pi.single i ((2 : ZMod 3)*w i) : I → ZMod 3) t
      rw [hcoord,← mul_assoc]
      by_cases ht : t = i
      · subst t
        rw [Pi.single_eq_same]
        change w i+((quartetTernaryScalar ((ρ g).left i)).val*
          (quartetTernaryScalar ((ρ g).left i)).val)*w i = 2*w i
        rw [ternaryScalar_square,one_mul]
        ring
      · rw [Pi.single_eq_of_ne ht]
        change w t+((quartetTernaryScalar ((ρ g).left i)).val*
          (quartetTernaryScalar ((ρ g).left t)).val)*w t = 0
        rw [ternaryScalar_mul_of_ne (hi t ht),neg_one_mul,add_neg_cancel]
    rw [← he]
    exact S.add_mem hw (S.smul_mem c (hS g w hw))
  have hcoord (t : I) (z : ZMod 3) : Pi.single t z ∈ S := by
    obtain ⟨b,hb⟩ := htrans i t
    let d := (quartetTernaryScalar ((ρ b).left t)).val*((2 : ZMod 3)*w i)
    have hd : d ≠ 0 := mul_ne_zero (Units.ne_zero _) (mul_ne_zero (by decide) hwne)
    have hs := hS b _ hproj
    rw [wreathCoordinateRepresentation_single,hb,quartetTernaryRepresentation_apply] at hs
    change Pi.single t d ∈ S at hs
    have hsm : (z/d) • Pi.single t d = Pi.single t z := by
      funext u
      by_cases hu : u = t
      · subst u
        change (z/d)*(Pi.single t d : I → ZMod 3) t = (Pi.single t z : I → ZMod 3) t
        rw [Pi.single_eq_same,Pi.single_eq_same,div_mul_cancel₀ _ hd]
      · change (z/d)*(Pi.single t d : I → ZMod 3) u = (Pi.single t z : I → ZMod 3) u
        rw [Pi.single_eq_of_ne hu,Pi.single_eq_of_ne hu,mul_zero]
    rw [← hsm]
    exact S.smul_mem (z/d) hs
  apply eq_top_iff.mpr
  intro z _
  have hsum : (∑ t : I, Pi.single t (z t)) = z := by
    funext t
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single t]
    · exact Pi.single_eq_same _ _
    · intro u _ hu
      exact Pi.single_eq_of_ne hu.symm _
    · simp
  rw [← hsum]
  exact S.sum_mem fun t _ => hcoord t (z t)

/-- The ternary coordinate action detects every actual signed coordinate
and every faithful block permutation. -/
theorem ternary_sign_wreath_eq_one_of_coordinate_action [FaithfulSMul Q I]
    (a : R) (ha : ∀ v : I → ZMod 3, wreathCoordinateRepresentation ρ quartetTernaryRepresentation a v = v) :
    ρ a = 1 := by
  classical
  have hs (i : I) : Pi.single ((ρ a).right • i) (quartetTernaryScalar ((ρ a).left ((ρ a).right • i))).val =
      (Pi.single i 1 : I → ZMod 3) := by
    simpa only [wreathCoordinateRepresentation_single,quartetTernaryRepresentation_apply,mul_one]
      using ha (Pi.single i 1)
  have ht (i : I) : (ρ a).right • i = i := by
    by_contra h
    have he := congrFun (hs i) ((ρ a).right • i)
    rw [Pi.single_eq_same,Pi.single_eq_of_ne h] at he
    exact (Units.ne_zero _) he
  have hright : (ρ a).right = 1 := eq_of_smul_eq_smul fun i => (ht i).trans (one_smul _ i).symm
  apply SemidirectProduct.ext
  · funext i
    have he := congrFun (hs i) i
    rw [ht i,Pi.single_eq_same,Pi.single_eq_same] at he
    exact ternary_scalar_injective he
  · exact hright

/-- info: 'Erdos1162.mixed_ternary_sign_submodule_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixed_ternary_sign_submodule_eq_top

end Erdos1162
