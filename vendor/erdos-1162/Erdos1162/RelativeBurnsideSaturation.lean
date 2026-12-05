module

public import Erdos1162.RelativeBurnsideExact
public import Erdos1162.NormalGenerationNumber
import Mathlib.Tactic

/-!
# Saturation of normal generation across a homomorphism

For `D ⊴ G` contained in `N`, `relativeIndex_factors_of_normal` factors the index of `D` in `N`
across a homomorphism's kernel and image. For a surjection `f` from a finite `2`-group and `N ⊴ G`,
suppose `N` needs at least `b+d` ambient normal generators, while `K = N ∩ ker f` and `f(N)` need at
most `b` and `d`, respectively. Then `relativeBurnside_saturation_of_intersection_image` makes both
bounds exact and gives
`[ker f,N] ≤ relativeBurnsideDenominator K = relativeBurnsideDenominator N ∩ K`.
-/

public section

open scoped commutatorElement

namespace Erdos1162

/-- A normal subgroup index factors across the actual kernel and image of a homomorphism. -/
theorem relativeIndex_factors_of_normal {G H : Type*} [Group G] [Group H]
    (f : G →* H) (D N : Subgroup G) [D.Normal] (hDN : D ≤ N) :
    (D ⊓ (N ⊓ f.ker)).relIndex (N ⊓ f.ker) * (D.map f).relIndex (N.map f) = D.relIndex N := by
  let B := N ⊓ f.ker
  have hs : (D ⊔ f.ker) ⊓ N = D ⊔ B := by
    apply le_antisymm
    · intro x hx
      obtain ⟨d,hd,k,hk,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx.1
      have hkN : k ∈ N := by
        have h := N.mul_mem (N.inv_mem (hDN hd)) hx.2
        simpa only [inv_mul_cancel_left] using h
      exact (D ⊔ B).mul_mem ((le_sup_left : D ≤ D ⊔ B) hd)
        ((le_sup_right : B ≤ D ⊔ B) ⟨hkN,hk⟩)
    · exact sup_le (le_inf le_sup_left hDN) (le_inf (inf_le_right.trans le_sup_right) inf_le_left)
  have hi := Subgroup.relIndex_inf_mul_relIndex D (D ⊔ f.ker) N
  rw [hs,Subgroup.relIndex_sup_left,inf_eq_left.mpr le_sup_left,← Subgroup.comap_map_eq f D,
    Subgroup.relIndex_comap] at hi
  rw [Subgroup.inf_relIndex_right]
  exact hi

/-- Saturation of the actual intersection/image bound identifies the original
relative denominator on the kernel intersection. -/
theorem relativeBurnside_saturation_of_intersection_image {G H : Type} [Group G] [Group H]
    [Finite G] [Finite H] (f : G →* H) (hf : Function.Surjective f)
    (hG : IsPGroup 2 G) (N : Subgroup G) [N.Normal] (b d : ℕ)
    (hN : b+d ≤ normalGenerationNumber N) (hKer : normalGenerationNumber (N ⊓ f.ker) ≤ b) (hImage : normalGenerationNumber (N.map f) ≤ d) :
    normalGenerationNumber (N ⊓ f.ker) = b ∧ normalGenerationNumber (N.map f) = d ∧
      relativeBurnsideDenominator (N ⊓ f.ker) = relativeBurnsideDenominator N ⊓ (N ⊓ f.ker) ∧
      ⁅f.ker,N⁆ ≤ relativeBurnsideDenominator (N ⊓ f.ker) := by
  let B := N ⊓ f.ker
  let P := N.map f
  let : P.Normal := Subgroup.Normal.map inferInstance _ hf
  let D := relativeBurnsideDenominator N
  let : D.Normal := inferInstanceAs (Subgroup.normalClosure (relativeBurnsideDefects N)).Normal
  let D₀ := relativeBurnsideDenominator B
  have hsum : normalGenerationNumber N ≤ normalGenerationNumber B + normalGenerationNumber P :=
    normalGenerationNumber_le_add_of_le f hf N le_rfl le_rfl
  change normalGenerationNumber B ≤ b at hKer
  change normalGenerationNumber P ≤ d at hImage
  have hb : normalGenerationNumber B = b := by omega
  have hd : normalGenerationNumber P = d := by omega
  have htot : normalGenerationNumber N = b+d := by omega
  have hle : D₀ ≤ D ⊓ B := le_inf (relativeBurnsideDenominator_mono inf_le_left)
    (relativeBurnsideDenominator_le B)
  have hmul := relativeIndex_factors_of_normal f D N (relativeBurnsideDenominator_le N)
  change (D ⊓ B).relIndex B * ((relativeBurnsideDenominator N).map f).relIndex P =
    (relativeBurnsideDenominator N).relIndex N at hmul
  rw [map_relativeBurnsideDenominator_of_surjective f hf N,
    relativeBurnside_relIndex_eq_pow_normalGen (hG.of_surjective f hf) P,hd,
    relativeBurnside_relIndex_eq_pow_normalGen hG N,htot,pow_add] at hmul
  have hbpos : 0 < 2^b := by positivity
  have hdpos : 0 < 2^d := by positivity
  have he : (D ⊓ B).relIndex B = 2^b := le_antisymm
    (Nat.le_of_mul_le_mul_right hmul.le hdpos) (Nat.le_of_mul_le_mul_right hmul.ge hdpos)
  have hj := Subgroup.relIndex_mul_relIndex D₀ (D ⊓ B) B hle inf_le_right
  change D₀.relIndex (D ⊓ B) * (D ⊓ B).relIndex B = (relativeBurnsideDenominator B).relIndex B at hj
  rw [he,relativeBurnside_relIndex_eq_pow_normalGen hG B,hb] at hj
  have hj1 : D₀.relIndex (D ⊓ B) = 1 := by
    apply le_antisymm
    · apply Nat.le_of_mul_le_mul_right _ hbpos
      simpa only [one_mul] using hj.le
    · apply Nat.le_of_mul_le_mul_right _ hbpos
      simpa only [one_mul] using hj.ge
  have hD₀ : D₀ = D ⊓ B := le_antisymm hle (Subgroup.relIndex_eq_one.mp hj1)
  refine ⟨hb,hd,hD₀,?_⟩
  change ⁅f.ker,N⁆ ≤ D₀
  rw [hD₀]
  exact le_inf (commutator_le_relativeBurnsideDenominator _ _)
    (le_inf (Subgroup.commutator_le_right _ _) (Subgroup.commutator_le_left _ _))

/-- info: 'Erdos1162.relativeBurnside_saturation_of_intersection_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms relativeBurnside_saturation_of_intersection_image

end Erdos1162
