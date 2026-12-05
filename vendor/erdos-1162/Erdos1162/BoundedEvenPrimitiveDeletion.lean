module

public import Erdos1162.EvenPrimitiveAffineDeletion

/-!
# Forward rows for bounded even primitive actions

Assuming the coarse count `|Sub(S_n)| ≤ 2^((1/16 + δ) n²)` for every `δ > 0` and all large `n`,
`even_primitive_local_forward_row` bounds the family ratio of subgroups of `S_n` inducing a fixed
primitive action of even degree `w ≥ 6` by `K 2^(-n/256) / n` times the sum of the total ratios in
degrees below `n`, for all large `n`. `bounded_even_primitive_forward_row` gives the same row for
all such actions below the cutoff (`HasBoundedEvenPrimitiveAction W`), and
`primitive_eight_forward_row` specializes it to primitive actions of degree eight.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- Either kind of minimal normal subgroup pays the same forward row for a
primitive action of even local degree at least six. -/
theorem even_primitive_local_forward_row {w : ℕ} (he : Even w) (h₆ : 6 ≤ w)
    (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w))
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  let := hU
  let x : Fin w := ⟨0,by omega⟩
  let y : Fin w := ⟨1,by omega⟩
  obtain ⟨g,hg⟩ := exists_smul_eq U x y
  let : Nontrivial U := ⟨⟨g,1,by
    rintro rfl
    exact Nat.zero_ne_one (congrArg Fin.val ((one_smul U x).symm.trans hg))⟩⟩
  obtain ⟨N,hN,hne,hmin⟩ := exists_nontrivial_minimal_normal_subgroup U
  let := hN
  by_cases hc : IsMulCommutative N
  · let := hc
    exact even_primitive_affine_local_forward_row he h₆ U hU N hne hmin hcoarse
  obtain ⟨D,C,p,hp,_⟩ := primitive_nonabelian_minimal_normal_cover (by omega) U hU N hmin hc
  obtain ⟨k,hk⟩ := he
  exact strict_semisimple_cover_forward_row U
    (HasStrictSemisimpleCover.of_quotient_cover U N D (by omega) C p hp) hcoarse

/-- A marked primitive action of even width between six and the strict cutoff. -/
def HasBoundedEvenPrimitiveAction (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ w : ℕ, w < W ∧ 6 ≤ w ∧ Even w ∧ ∃ U : Subgroup (Perm (Fin w)),
    IsPreprimitive U (Fin w) ∧ ∃ u, InducesLocalAction H u U

/-- All bounded primitive actions of even local degree at least six give
one earlier-degree row, uniformly in both ambient parities. -/
theorem bounded_even_primitive_forward_row (W : ℕ)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedEvenPrimitiveAction W) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  classical
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) // 6 ≤ w.val ∧ Even w.val ∧ IsPreprimitive U (Fin w.val)}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  have hrow (t : T) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (P t n) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
    exact even_primitive_local_forward_row t.2.property.2.1 t.2.property.1 t.2.val t.2.property.2.2 hcoarse
  choose K hK hrow using hrow
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasBoundedEvenPrimitiveAction W H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t n H}
  have hm (H : Src) : ∃ t : T, P t n H.val := by
    obtain ⟨w,hw,h6,he,U,hU,u,hu⟩ := H.property
    exact ⟨⟨⟨w,hw⟩,U,h6,he,hU⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hm H).choose,H.val,(hm H).choose_spec⟩
  have hi : Function.Injective mark := fun _ _ h =>
    Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) h)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src : ℝ) ≤ ∑ t, (Nat.card (Rows t) : ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t)).trans_eq
  simp only [mul_div_assoc,← Finset.sum_mul]
  rfl

/-- The complete primitive width-eight family is a specialization of the
bounded even-width comparison. -/
theorem primitive_eight_forward_row
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ (U : Subgroup (Perm (Fin 8))), IsPreprimitive U (Fin 8) ∧
        ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  obtain ⟨K,hK,hrow⟩ := bounded_even_primitive_forward_row 9 hcoarse
  refine ⟨K,hK,hrow.mono fun n hn => (familyRatio_mono n ?_).trans hn⟩
  rintro _ ⟨U,hp,u,hu⟩
  exact ⟨8,by decide,by decide,by decide,U,hp,u,hu⟩

end Erdos1162

/-- info: 'Erdos1162.bounded_even_primitive_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.bounded_even_primitive_forward_row

/-- info: 'Erdos1162.primitive_eight_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.primitive_eight_forward_row
