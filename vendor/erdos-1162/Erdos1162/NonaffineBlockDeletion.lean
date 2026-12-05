module

public import Erdos1162.OriginalBlockQuotientCover
public import Erdos1162.BoundedSemisimpleCover

/-!
# Forward row for block systems with nonaffine primitive components

Let `U ≤ S_{v+2}` permute at least two blocks transitively, each of size at least two. A transitive
normal subgroup of the block component with a direct power decomposition, or a nonabelian minimal
normal subgroup of a primitive component, yields a strict semisimple cover or a surjection onto `U`
from some `C ≤ S_v`. If for every `δ > 0` the subgroup count of `S_n` is eventually at most
`2^((1/16+δ)n²)`, `direct_cover_two_label_forward_row` gives an eventual exponential forward bound
from the surjection, and `nonaffine_original_block_forward_row` gives one in the latter component
case.
-/

public section

open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

/-- A nontrivial compression kernel supplies a strict semisimple cover. If the
kernel is trivial, the same comparison group covers the entire local action. -/
theorem original_block_strict_cover {v : ℕ} {X : Type} [Finite X]
    (U : Subgroup (Perm (Fin (v+2)))) [MulAction U X] [IsPretransitive U X]
    (b : Fin (v+2) → X) (hb : ∀ (a : U) y, b (a • y) = a • b y) (x₀ : X)
    (hr : 2 ≤ Nat.card (b ⁻¹' {x₀})) (hs : 2 ≤ Nat.card X)
    (S : Subgroup (inducedGroup (stabilizer U (b ⁻¹' {x₀})) (b ⁻¹' {x₀}))) [S.Normal] [IsPretransitive S (b ⁻¹' {x₀})]
    (D : DirectPowerDecomposition S) :
    HasStrictSemisimpleCover U ∨
      ∃ C : Subgroup (Perm (Fin v)), ∃ f : C →* U, Function.Surjective f := by
  obtain ⟨E,hE,⟨n,⟨e⟩⟩,C,f,hf⟩ := original_block_quotient_cover U b hb x₀ hr hs S D
  cases n with
  | zero =>
    right
    have hbot : E = ⊥ := by
      apply le_antisymm _ bot_le
      intro g hg
      have h : (⟨g,hg⟩ : E) = 1 := e.injective (Subsingleton.elim _ _)
      exact congrArg Subtype.val h
    subst E
    exact ⟨C,QuotientGroup.quotientBot.toMonoidHom.comp f,
      QuotientGroup.quotientBot.surjective.comp hf⟩
  | succ n =>
    left
    refine HasStrictSemisimpleCover.of_quotient_cover U E ?_ (by omega) C f hf
    exact {
      T := D.T, n := n+1, n_pos := Nat.succ_pos _, equiv := e }

/-- The nonabelian minimal normal subgroup of a primitive block component
supplies the transitive local group used in block compression. -/
theorem nonaffine_original_block_strict_cover {v : ℕ} {X : Type} [Finite X]
    (U : Subgroup (Perm (Fin (v+2)))) [MulAction U X] [IsPretransitive U X]
    (b : Fin (v+2) → X) (hb : ∀ (a : U) y, b (a • y) = a • b y) (x₀ : X)
    (hr : 2 ≤ Nat.card (b ⁻¹' {x₀})) (hs : 2 ≤ Nat.card X)
    (S : Subgroup (inducedGroup (stabilizer U (b ⁻¹' {x₀})) (b ⁻¹' {x₀}))) [S.Normal]
    (hP : IsPreprimitive (inducedGroup (stabilizer U (b ⁻¹' {x₀})) (b ⁻¹' {x₀})) (b ⁻¹' {x₀}))
    (hmin : ∀ K : Subgroup (inducedGroup (stabilizer U (b ⁻¹' {x₀})) (b ⁻¹' {x₀})), K.Normal → K ≤ S → K = ⊥ ∨ K = S)
    (hnc : ¬ IsMulCommutative S) :
    HasStrictSemisimpleCover U ∨
      ∃ C : Subgroup (Perm (Fin v)), ∃ f : C →* U, Function.Surjective f := by
  let : IsPreprimitive (inducedGroup (stabilizer U (b ⁻¹' {x₀})) (b ⁻¹' {x₀})) (b ⁻¹' {x₀}) := hP
  have hfixed : fixedPoints S (b ⁻¹' {x₀}) ≠ Set.univ := by
    intro h
    have hone (m : S) : m = 1 := by
      apply Subtype.ext
      apply Subtype.ext
      apply Equiv.ext
      intro x
      have hx : x ∈ fixedPoints S (b ⁻¹' {x₀}) := by rw [h]; exact Set.mem_univ _
      exact (mem_fixedPoints.mp hx) m
    exact hnc ⟨⟨fun x y => by rw [hone x,one_mul,mul_one]⟩⟩
  let : IsPretransitive S (b ⁻¹' {x₀}) := IsQuasiPreprimitive.isPretransitive_of_normal hfixed
  obtain ⟨D⟩ := nonempty_directPowerDecomposition_of_minimal S hnc hmin
  exact original_block_strict_cover U b hb x₀ hr hs S D

/-- info: 'Erdos1162.nonaffine_original_block_strict_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonaffine_original_block_strict_cover

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- A cover of the full local group saves two labels even when the block
compression kernel is trivial. -/
theorem direct_cover_two_label_forward_row {v : ℕ} (U : Subgroup (Equiv.Perm (Fin (v+2))))
    (C : Subgroup (Equiv.Perm (Fin v))) (p : C →* U) (hp : Function.Surjective p)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Equiv.Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  have hv : (v:ℝ)+1 ≤ 2*(((v+2)/2:ℕ):ℝ) := by
    exact_mod_cast (show v+1 ≤ 2*((v+2)/2) by omega)
  have hwgt (b : ℕ) (J : Subgroup (Equiv.Perm (Fin b))) :
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        (1:ℝ)*((b+1:ℕ):ℝ)^0*(2:ℝ)^((0:ℝ)*b)*Nat.card (OrbitQuotientMap J C) := by
    simpa using (show (Nat.card (OrbitQuotientMap J U):ℝ) ≤ Nat.card (OrbitQuotientMap J C) by
      exact_mod_cast orbitQuotientMap_card_le_of_surjective J p hp)
  obtain ⟨K,hK,hrow⟩ := strict_width_quotient_comparison_recurrence (v+2) v 0 U C 1 0
    (by norm_num) (by linarith) (Eventually.of_forall hwgt) hcoarse
  refine ⟨K,hK,forward_row_of_strict_quotient_recurrence (by omega) U hK ?_⟩
  filter_upwards [hrow] with b hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos b).le)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg b)

/-- Either kernel branch gives the same forward row for an original block
system with a nonabelian minimal normal subgroup in its primitive component. -/
theorem nonaffine_original_block_forward_row {v : ℕ} {X : Type} [Finite X]
    (U : Subgroup (Perm (Fin (v+2)))) [MulAction U X] [IsPretransitive U X]
    (b : Fin (v+2) → X) (hb : ∀ (a : U) y, b (a • y) = a • b y) (x₀ : X)
    (hr : 2 ≤ Nat.card (b ⁻¹' {x₀})) (hs : 2 ≤ Nat.card X)
    (S : Subgroup (inducedGroup (stabilizer U (b ⁻¹' {x₀})) (b ⁻¹' {x₀}))) [S.Normal]
    (hP : IsPreprimitive (inducedGroup (stabilizer U (b ⁻¹' {x₀})) (b ⁻¹' {x₀})) (b ⁻¹' {x₀}))
    (hmin : ∀ K : Subgroup (inducedGroup (stabilizer U (b ⁻¹' {x₀})) (b ⁻¹' {x₀})), K.Normal → K ≤ S → K = ⊥ ∨ K = S)
    (hnc : ¬ IsMulCommutative S)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  rcases nonaffine_original_block_strict_cover U b hb x₀ hr hs S hP hmin hnc with h | ⟨C,p,hp⟩
  · exact strict_semisimple_cover_forward_row U h hcoarse
  · exact direct_cover_two_label_forward_row U C p hp hcoarse

end Erdos1162

/-- info: 'Erdos1162.nonaffine_original_block_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.nonaffine_original_block_forward_row
