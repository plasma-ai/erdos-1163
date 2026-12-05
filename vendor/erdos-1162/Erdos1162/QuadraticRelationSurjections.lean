module

public import Erdos1162.BinaryLinearMapCount
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Linarith

/-!
# Surjection tuples under quadratic relations

For a relation space `B` of binary coefficient vectors, `surjectionTuples E B q v` consists of
surjective linear maps `s_i : E → V_i` satisfying `∑_i b_i(q_i ∘ s_i) = v(b)` for every `b ∈ B`. If
every `V_i` has dimension at least two, then `two_mul_finrank_relation_le_sum_finrank` gives
`2 dim B ≤ ∑_i dim V_i`. Assuming `PullbackMultiplicityAtMost q M E`, which bounds each factor's
multiplicity for every prescribed pullback, `natCard_surjectionTuples_le` bounds the tuple count by
`M^(dim B) · 2^(dim E · (∑_i dim V_i - 2 dim B))`.
-/

@[expose] public section

namespace Erdos1162

open Module

section PullbackMultiplicity

variable {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod 2) (V i)]

/-- A family `q = (q_i)` of quadratic forms on binary spaces `V_i` has pullback multiplicity
at most `M` on a binary space `E` if for every factor `i` and every quadratic form `Φ` on `E`,
at most `M` surjective linear maps `s : E → V_i` satisfy `q_i ∘ s = Φ`. -/
def PullbackMultiplicityAtMost (q : ∀ i, QuadraticForm (ZMod 2) (V i)) (M : ℕ)
    (E : Type*) [AddCommGroup E] [Module (ZMod 2) E] : Prop :=
  ∀ (i : ι) (Φ : QuadraticForm (ZMod 2) E),
    Nat.card {s : E →ₗ[ZMod 2] V i // Function.Surjective s ∧ (q i).comp s = Φ} ≤ M

end PullbackMultiplicity

variable {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module (ZMod 2) (V i)] {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]

/-- The set `𝒯_E(B, q, v)` of surjection tuples with prescribed combined forms: the families
`s = (s_i)` of surjective linear maps `s_i : E → V_i` with `∑_i b_i (q_i ∘ s_i) = v(b)` for
every relation `b` of the relation space `B ≤ 𝔽₂^ι`. -/
def surjectionTuples (E : Type*) [AddCommGroup E] [Module (ZMod 2) E]
    (B : Submodule (ZMod 2) (ι → ZMod 2)) (q : ∀ i, QuadraticForm (ZMod 2) (V i))
    (v : B → QuadraticForm (ZMod 2) E) : Set (∀ i, E →ₗ[ZMod 2] V i) :=
  {s | (∀ i, Function.Surjective (s i)) ∧
    ∀ b : B, ∑ i, (b : ι → ZMod 2) i • (q i).comp (s i) = v b}

/-- A family of linear maps lies in `𝒯_E(B, q, v)` exactly when every map is surjective and
`∑_i b_i (q_i ∘ s_i) = v(b)` for every `b ∈ B`. -/
theorem mem_surjectionTuples {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {q : ∀ i, QuadraticForm (ZMod 2) (V i)} {v : B → QuadraticForm (ZMod 2) E}
    {s : ∀ i, E →ₗ[ZMod 2] V i} :
    s ∈ surjectionTuples E B q v ↔ (∀ i, Function.Surjective (s i)) ∧
      ∀ b : B, ∑ i, (b : ι → ZMod 2) i • (q i).comp (s i) = v b :=
  Iff.rfl

/-- Over finite-dimensional spaces the set `𝒯_E(B, q, v)` of surjection tuples is finite. -/
instance finite_surjectionTuples [FiniteDimensional (ZMod 2) E]
    [∀ i, FiniteDimensional (ZMod 2) (V i)] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i)) (v : B → QuadraticForm (ZMod 2) E) :
    Finite (surjectionTuples E B q v) :=
  have (i : ι) : Finite (E →ₗ[ZMod 2] V i) := Module.finite_of_finite (ZMod 2)
  Subtype.finite

/-- A relation space is small: if every `V_i` has dimension at least two, then
`2 dim B ≤ ∑_i dim V_i` for every `B ≤ 𝔽₂^ι`. Two independent vectors `x_i, y_i` in each
`V_i` embed `B × B` into `∏_i V_i` by `(b, b') ↦ (b_i x_i + b'_i y_i)_i`. -/
theorem two_mul_finrank_relation_le_sum_finrank (B : Submodule (ZMod 2) (ι → ZMod 2))
    (hV : ∀ i, 2 ≤ finrank (ZMod 2) (V i)) :
    2 * finrank (ZMod 2) B ≤ ∑ i, finrank (ZMod 2) (V i) := by
  have hpos (i : ι) : 0 < finrank (ZMod 2) (V i) := by have := hV i; omega
  have (i : ι) : FiniteDimensional (ZMod 2) (V i) := Module.finite_of_finrank_pos (hpos i)
  -- two independent vectors in each factor
  have hpair (i : ι) : ∃ x y : V i, LinearIndependent (ZMod 2) ![x, y] := by
    have : Nontrivial (V i) := Module.nontrivial_of_finrank_pos (hpos i)
    obtain ⟨x, hx⟩ := exists_ne (0 : V i)
    obtain ⟨y, hy⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ZMod 2)
      (by have := hV i; omega) hx
    exact ⟨x, y, hy⟩
  choose x y hxy using hpair
  let f : (B × B) →ₗ[ZMod 2] ((i : ι) → V i) :=
    { toFun := fun p i => (p.1 : ι → ZMod 2) i • x i + (p.2 : ι → ZMod 2) i • y i
      map_add' := fun p p' => by
        funext i
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, add_smul]
        abel
      map_smul' := fun c p => by
        funext i
        simp [smul_add, mul_smul] }
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have h (i : ι) := LinearIndependent.pair_iff.mp (hxy i) _ _ (congrFun hp i)
    exact Prod.ext (Subtype.ext (funext fun i => (h i).1)) (Subtype.ext (funext fun i => (h i).2))
  calc
    2 * finrank (ZMod 2) B = finrank (ZMod 2) (B × B) := by rw [Module.finrank_prod, two_mul]
    _ ≤ finrank (ZMod 2) ((i : ι) → V i) := LinearMap.finrank_le_finrank_of_injective hf
    _ = ∑ i, finrank (ZMod 2) (V i) := Module.finrank_pi_fintype (ZMod 2)

/-- A relation space `B ≤ 𝔽₂^ι` has a set `P` of `dim B` pivot coordinates with a dual basis:
for each `j ∈ P` some `b ∈ B` has `b_i = δ_ij` for all `i ∈ P`. -/
private theorem exists_pivot_finset [DecidableEq ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) :
    ∃ P : Finset ι, P.card = finrank (ZMod 2) B ∧
      ∀ j ∈ P, ∃ b ∈ B, ∀ i ∈ P, b i = if i = j then 1 else 0 := by
  classical
  -- `P` spans when the restriction of `B` to the coordinates in `P` is onto
  let Spans (P : Finset ι) : Prop := ∀ x : ι → ZMod 2, ∃ b ∈ B, ∀ i ∈ P, b i = x i
  obtain ⟨P, hP, hmax⟩ := Finset.exists_max_image (Finset.univ.filter Spans) Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => ⟨0, B.zero_mem, by simp⟩⟩⟩
  have hPs : Spans P := (Finset.mem_filter.mp hP).2
  -- a maximal spanning `P` also separates the elements of `B`
  have hsep (b : ι → ZMod 2) (hb : b ∈ B) (hbP : ∀ i ∈ P, b i = 0) : b = 0 := by
    by_contra hne
    obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
      by_contra h
      exact hne (funext fun j => not_not.mp (not_exists.mp h j))
    have hjP : j ∉ P := fun h => hj (hbP j h)
    have hbj : b j = 1 := by
      revert hj
      generalize b j = a
      revert a
      decide
    have hins : Spans (insert j P) := by
      intro x
      obtain ⟨b', hb', hb'P⟩ := hPs x
      refine ⟨b' + (x j - b' j) • b, B.add_mem hb' (B.smul_mem _ hb), ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp [hbj]
      · simp [hb'P i hi, hbP i hi]
    have h := hmax (insert j P) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hins⟩)
    rw [Finset.card_insert_of_notMem hjP] at h
    omega
  let π (b : B) (i : P) : ZMod 2 := (b : ι → ZMod 2) i
  have hπ : Function.Bijective π := by
    constructor
    · intro b b' h
      apply Subtype.ext
      apply sub_eq_zero.mp
      apply hsep _ (B.sub_mem b.2 b'.2)
      intro i hi
      simpa [π, sub_eq_zero] using congrFun h ⟨i, hi⟩
    · intro y
      obtain ⟨b, hb, hbP⟩ := hPs fun i => if h : i ∈ P then y ⟨i, h⟩ else 0
      exact ⟨⟨b, hb⟩, funext fun i => by simp [π, hbP i i.2]⟩
  have hcard := Nat.card_congr (Equiv.ofBijective π hπ)
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_coe] at hcard
  refine ⟨P, (Nat.pow_right_injective le_rfl hcard).symm, fun j _ => ?_⟩
  obtain ⟨b, hb, hbP⟩ := hPs fun i => if i = j then 1 else 0
  exact ⟨b, hb, hbP⟩

/-- Surjection tuples under quadratic relations: if every `V_i` has dimension at least two and
`q` has pullback multiplicity at most `M` on `E`, then
`|𝒯_E(B, q, v)| ≤ M^(dim B) · 2^(dim E · (∑_i dim V_i - 2 dim B))`. The maps off a set of
pivot coordinates determine the pullback at each pivot, which leaves at most `M` choices. -/
theorem natCard_surjectionTuples_le [FiniteDimensional (ZMod 2) E]
    [∀ i, FiniteDimensional (ZMod 2) (V i)] (hV : ∀ i, 2 ≤ finrank (ZMod 2) (V i))
    (B : Submodule (ZMod 2) (ι → ZMod 2)) (q : ∀ i, QuadraticForm (ZMod 2) (V i))
    (v : B → QuadraticForm (ZMod 2) E) {M : ℕ} (hM : PullbackMultiplicityAtMost q M E) :
    Nat.card (surjectionTuples E B q v) ≤
      M ^ finrank (ZMod 2) B *
        2 ^ (finrank (ZMod 2) E * (∑ i, finrank (ZMod 2) (V i) - 2 * finrank (ZMod 2) B)) := by
  classical
  obtain ⟨P, hPcard, hpivot⟩ := exists_pivot_finset B
  choose! β hβB hβ using hpivot
  have (i : ι) : Finite (E →ₗ[ZMod 2] V i) := Module.finite_of_finite (ZMod 2)
  -- the maps off the pivots
  let Off := ∀ i : {i // i ∉ P}, E →ₗ[ZMod 2] V i
  let : Fintype Off := Fintype.ofFinite Off
  -- the pullback at the pivot `j` forced by the maps off the pivots
  let Φ (t : Off) (j : {j // j ∈ P}) : QuadraticForm (ZMod 2) E :=
    v ⟨β j, hβB j j.2⟩ - ∑ i : {i // i ∉ P}, β j i • (q i).comp (t i)
  let S (t : Off) (j : {j // j ∈ P}) :=
    {σ : E →ₗ[ZMod 2] V j // Function.Surjective σ ∧ (q j).comp σ = Φ t j}
  have hpullback (s : surjectionTuples E B q v) (j : {j // j ∈ P}) :
      (q j).comp (s.1 j) = Φ (fun i => s.1 i) j := by
    have hrel := s.2.2 ⟨β j, hβB j j.2⟩
    dsimp only at hrel
    rw [← Finset.sum_add_sum_compl P,
      Finset.sum_eq_single_of_mem (j : ι) j.2 fun i hi hij => by
        rw [hβ j j.2 i hi, ite_eq_right hij, zero_smul],
      hβ j j.2 j j.2, ite_eq_left rfl, one_smul,
      Finset.sum_subtype Pᶜ (p := (· ∉ P)) (fun i => Finset.mem_compl)] at hrel
    exact eq_sub_of_add_eq hrel
  let split (s : surjectionTuples E B q v) : Σ t : Off, ∀ j, S t j :=
    ⟨fun i => s.1 i, fun j => ⟨s.1 j, s.2.1 j, hpullback s j⟩⟩
  have hsplit : Function.Injective split := by
    let join (p : Σ t : Off, ∀ j, S t j) : ∀ i, E →ₗ[ZMod 2] V i :=
      fun i => if h : i ∈ P then (p.2 ⟨i, h⟩).1 else p.1 ⟨i, h⟩
    have hjoin (s : surjectionTuples E B q v) : join (split s) = s.1 := by
      funext i
      by_cases h : i ∈ P <;> simp [join, split, h]
    intro s s' h
    exact Subtype.ext (by rw [← hjoin s, ← hjoin s', h])
  have hoff : ∑ i : {i // i ∉ P}, finrank (ZMod 2) (V i) ≤
      ∑ i, finrank (ZMod 2) (V i) - 2 * finrank (ZMod 2) B := by
    have hsum : ∑ i ∈ P, finrank (ZMod 2) (V i) + ∑ i : {i // i ∉ P}, finrank (ZMod 2) (V i) =
        ∑ i, finrank (ZMod 2) (V i) := by
      rw [← Finset.sum_add_sum_compl P,
        Finset.sum_subtype Pᶜ (p := (· ∉ P)) (fun i => Finset.mem_compl)]
    have hpiv : 2 * finrank (ZMod 2) B ≤ ∑ i ∈ P, finrank (ZMod 2) (V i) := by
      calc
        2 * finrank (ZMod 2) B = ∑ _i ∈ P, 2 := by
          rw [Finset.sum_const, hPcard, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun i _ => hV i
    omega
  calc
    Nat.card (surjectionTuples E B q v) ≤ Nat.card (Σ t : Off, ∀ j, S t j) :=
      Nat.card_le_card_of_injective split hsplit
    _ = ∑ t : Off, ∏ j, Nat.card (S t j) := by
      rw [Nat.card_sigma]
      simp only [Nat.card_pi]
    _ ≤ ∑ _t : Off, M ^ P.card := by
      apply Finset.sum_le_sum
      intro t _
      calc
        ∏ j, Nat.card (S t j) ≤ M ^ (Finset.univ : Finset {j // j ∈ P}).card :=
          Finset.prod_le_pow_card _ _ _ fun j _ => hM j (Φ t j)
        _ = M ^ P.card := by rw [Finset.card_univ, Fintype.card_coe]
    _ = Nat.card Off * M ^ P.card := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
    _ = 2 ^ (finrank (ZMod 2) E * ∑ i : {i // i ∉ P}, finrank (ZMod 2) (V i)) * M ^ P.card := by
      rw [Nat.card_pi]
      simp only [natCard_linearMap, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
    _ ≤ _ := by
      rw [hPcard, mul_comm]
      exact Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hoff))

end Erdos1162
