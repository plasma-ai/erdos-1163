module

public import Erdos1162.BiprimeFactors
public import Erdos1162.LowRankUpperBound
public import Erdos1162.PermutationSylow
public import Erdos1162.TransitiveGeneration
import Mathlib.Data.SetLike.Fintype
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-rank permutation groups with at most two prime divisors

`card_subgroups_of_two_sylow_factors` bounds the number of rank-at-most-`d` subgroups of `S_n`
contained in products of two Sylow subgroups. Subgroups whose orders have at most two distinct prime
divisors and whose ranks are at most `transitiveGeneratorCeiling n` have count `2^o(n²)` and family
ratio tending to zero. Assuming the transitive generator bound,
`transitive_count_iff_high_rank_three_primes` reduces the subquadratic exponent for the transitive
count to transitive groups above the rank cutoff with at least three distinct prime divisors.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Erdos1162

private abbrev SylowTuple (n d : ℕ) :=
  Σ p : {i : Fin (n+1) // (i : ℕ).Prime},
    Σ P : Sylow (p.val : ℕ) (Equiv.Perm (Fin n)), Fin d → P

private theorem card_sylowTuple (n d : ℕ) :
    Nat.card (SylowTuple n d) ≤ (n+1) * (n.factorial * 2 ^ (n*d)) := by
  classical
  let I := {i : Fin (n+1) // (i : ℕ).Prime}
  have hprime (p : I) : Nat.card (Σ P : Sylow (p.val : ℕ) (Equiv.Perm (Fin n)), Fin d → P) ≤
      n.factorial * 2 ^ (n*d) := by
    let : Fact (p.val : ℕ).Prime := ⟨p.property⟩
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _ : Sylow (p.val : ℕ) (Equiv.Perm (Fin n)), 2 ^ (n*d) := by
        apply Finset.sum_le_sum
        intro P _
        rw [Nat.card_fun, Nat.card_fin, pow_mul]
        exact Nat.pow_le_pow_left (card_permutation_sylow_le_two_pow n (p.val : ℕ) P) d
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
        exact Nat.mul_le_mul_right _ (card_permutation_sylows_le_factorial n (p.val : ℕ))
  change Nat.card (Σ p : I, Σ P : Sylow (p.val : ℕ) (Equiv.Perm (Fin n)), Fin d → P) ≤ _
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : I, n.factorial * 2 ^ (n*d) := Finset.sum_le_sum fun p _ => hprime p
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      have hi : Nat.card I ≤ n+1 := (Nat.card_le_card_of_injective (fun i : I => i.val)
        Subtype.val_injective).trans_eq (Nat.card_fin _)
      simpa using Nat.mul_le_mul_right (n.factorial * 2 ^ (n*d)) hi

/-- A permutation subgroup contained in the set of products from two fixed Sylow subgroups
is determined by two tuples of Sylow elements encoding its generators. -/
theorem card_subgroups_of_two_sylow_factors (n d : ℕ)
    (T : Subgroup (Equiv.Perm (Fin n)) → Prop)
    (hT : ∀ H, T H → ∃ (p q : {i : Fin (n+1) // (i : ℕ).Prime})
      (P : Sylow (p.val : ℕ) (Equiv.Perm (Fin n)))
      (Q : Sylow (q.val : ℕ) (Equiv.Perm (Fin n))),
        ∀ h : H, ∃ x : P, ∃ y : Q, (x.val : Equiv.Perm (Fin n)) * y.val = h.val) :
    Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // T H ∧ Group.rank H ≤ d} ≤
      ((n+1) * (n.factorial * 2 ^ (n*d))) ^ 2 := by
  classical
  let C := SylowTuple n d
  let tuple (c : C) (i : Fin d) : Equiv.Perm (Fin n) := (c.2.2 i).val
  let decode (c : C × C) := Subgroup.closure (Set.range fun i => tuple c.1 i * tuple c.2 i)
  let A := {H : Subgroup (Equiv.Perm (Fin n)) // T H ∧ Group.rank H ≤ d}
  have hcode (u : A) : ∃ c : C × C, decode c = u.val := by
    obtain ⟨p, q, P, Q, hpq⟩ := hT u.val u.property.1
    obtain ⟨f, hf, hmem⟩ := exists_closure_range_eq_of_rank_le u.property.2
    choose x y hxy using fun i => hpq ⟨f i, hmem i⟩
    refine ⟨(⟨p, P, x⟩, ⟨q, Q, y⟩), ?_⟩
    change Subgroup.closure (Set.range fun i => (x i).val * (y i).val) = u.val
    simpa only [hxy] using hf
  let code (u : A) := (hcode u).choose
  have hinj : Function.Injective code := by
    intro x y h
    exact Subtype.ext ((hcode x).choose_spec.symm.trans ((congrArg decode h).trans (hcode y).choose_spec))
  calc
    _ ≤ Nat.card (C × C) := Nat.card_le_card_of_injective code hinj
    _ = (Nat.card C) ^ 2 := by rw [Nat.card_prod, pow_two]
    _ ≤ _ := Nat.pow_le_pow_left (card_sylowTuple n d) 2

theorem transitiveBiprimeBudget_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((((n+1) * (n.factorial * 2^(n*transitiveGeneratorCeiling n)))^2 : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (ε * (n : ℝ)^2) := by
  have hs (n : ℕ) (h : 3 ≤ n) : n+1 ≤ n.factorial := by
    induction n, h using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [Nat.factorial_succ]
      exact le_trans (show n+1+1 ≤ (n+1)*(n+1) by nlinarith) (Nat.mul_le_mul_left _ ih)
  filter_upwards [transitiveSylowBudget_eventually (ε/4) (by positivity),
    eventually_ge_atTop (3 : ℕ)] with n h hn
  let d := transitiveGeneratorCeiling n
  let M := n.factorial * 2^(n*d)
  have hM : n+1 ≤ M := (hs n hn).trans <| Nat.le_mul_of_pos_right _ (by positivity)
  have hw : ((n+1) * M)^2 ≤ M^4 := by
    calc
      _ ≤ (M * M)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hM) 2
      _ = _ := by ring
  calc
    _ ≤ (((n.factorial * 2^(n*d) : ℕ) : ℝ))^4 := by exact_mod_cast hw
    _ ≤ ((2:ℝ) ^ (ε/4 * (n:ℝ)^2))^4 := pow_le_pow_left₀ (by positivity) h 4
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      push_cast
      ring

/-- The subgroup has at most two distinct prime divisors in its order, and can be
generated within the degree-dependent ceiling. -/
def IsBoundedRankBiprime (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  (Nat.card H).primeFactors.card ≤ 2 ∧ Group.rank H ≤ transitiveGeneratorCeiling n

private theorem card_biprime_groups_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) //
      (Nat.card H).primeFactors.card ≤ 2 ∧ Group.rank H ≤ transitiveGeneratorCeiling n} : ℝ) ≤
      (2 : ℝ) ^ (ε * (n : ℝ)^2) := by
  filter_upwards [eventually_ge_atTop 2, transitiveBiprimeBudget_eventually ε hε] with n hn hbound
  let d := transitiveGeneratorCeiling n
  let T (H : Subgroup (Equiv.Perm (Fin n))) := (Nat.card H).primeFactors.card ≤ 2
  have hc := card_subgroups_of_two_sylow_factors n d T
    (fun H h => exists_sylow_factors_of_card_primeFactors_le_two H hn h)
  exact (show (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // T H ∧ Group.rank H ≤ d} : ℝ) ≤
    (((n+1) * (n.factorial * 2 ^ (n*d))) ^ 2 : ℕ) by exact_mod_cast hc).trans hbound

/-- All permutation groups of order divisible by at most two primes and rank at most
Tracey's ceiling have subquadratic count, including groups with intransitive actions. -/
theorem biprime_groups_within_generator_ceiling_subquadratic :
    HasSubquadraticExponent (fun n => Nat.card {H // IsBoundedRankBiprime n H}) :=
  hasSubquadraticExponent_of_eventually_le card_biprime_groups_eventually

/-- Tracey's generator ceiling bounds the count of all transitive groups whose
orders have at most two distinct prime factors. -/
theorem transitive_biprime_count_of_generator_bound
    (hrank : ∀ n (H : transitiveSubgroups n), 2 ≤ n → (Nat.card H.val).primeFactors.card ≤ 2 →
      Group.rank H.val ≤ transitiveGeneratorCeiling n) :
    HasSubquadraticExponent (fun n => Nat.card {H : transitiveSubgroups n //
      (Nat.card H.val).primeFactors.card ≤ 2}) := by
  apply hasSubquadraticExponent_of_eventually_le
  intro ε hε
  filter_upwards [eventually_ge_atTop 2, card_biprime_groups_eventually ε hε] with n hn hbound
  let d := transitiveGeneratorCeiling n
  let T (H : Subgroup (Equiv.Perm (Fin n))) := (Nat.card H).primeFactors.card ≤ 2
  let f : {H : transitiveSubgroups n // T H.val} →
      {H : Subgroup (Equiv.Perm (Fin n)) // T H ∧ Group.rank H ≤ d} :=
    fun x => ⟨x.val.val, x.property, hrank n x.val hn x.property⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Subtype.ext (congrArg
      (fun H : {H : Subgroup (Equiv.Perm (Fin n)) // T H ∧ Group.rank H ≤ d} => H.val) h))
  exact le_trans (by exact_mod_cast Nat.card_le_card_of_injective f hf) hbound

/-- Under the generator bound, the remaining transitive groups require more than
the tuple cutoff and their orders have at least three distinct prime factors. -/
theorem transitive_count_iff_high_rank_three_primes
    (hgen : TransitiveGroupGeneratorBound) :
    HasSubquadraticExponent (fun n => Nat.card (transitiveSubgroups n)) ↔
      HasSubquadraticExponent (fun n => Nat.card {H : transitiveSubgroups n //
        rankCutoff n < Group.rank H.val ∧ 2 < (Nat.card H.val).primeFactors.card}) := by
  constructor
  · intro h ε hε
    obtain ⟨B, hB, hb⟩ := h ε hε
    refine ⟨B, hB, fun n => le_trans ?_ (hb n)⟩
    exact_mod_cast Finite.card_subtype_le (fun H : transitiveSubgroups n =>
      rankCutoff n < Group.rank H.val ∧ 2 < (Nat.card H.val).primeFactors.card)
  · intro h
    apply hasSubquadraticExponent_card_transitiveSubgroups_iff.mpr
    intro ε hε
    obtain ⟨A, hA, hfew⟩ := transitive_biprime_count_of_generator_bound (fun n H hn _ => by
      obtain ⟨S, hS, hc⟩ := hgen n H.val hn H.property
      exact (Group.rank_le hS).trans hc) ε hε
    obtain ⟨B, hB, hrest⟩ := h ε hε
    refine ⟨A+B, add_nonneg hA hB, fun n => ?_⟩
    classical
    let high (H : transitiveSubgroups n) := rankCutoff n < Group.rank H.val
    let few (H : transitiveSubgroups n) := (Nat.card H.val).primeFactors.card ≤ 2
    have hsplit := (Nat.card_congr (Equiv.sumCompl (fun x : Subtype high => few x.val))).symm
    rw [Nat.card_sum, Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter high
        (fun x => ¬ few x))] at hsplit
    let f : {x : Subtype high // few x.val} → Subtype few := fun x => ⟨x.val.val, x.property⟩
    have hinj : Function.Injective f := fun _ _ eq =>
      Subtype.ext (Subtype.ext (congrArg (fun z : Subtype few => z.val) eq))
    change (Nat.card (Subtype high) : ℝ) ≤ _
    rw [hsplit, Nat.cast_add, add_mul]
    apply add_le_add _ (by simpa only [high, few, not_le] using hrest n)
    exact le_trans (by exact_mod_cast Nat.card_le_card_of_injective f hinj) (hfew n)

/-- A subquadratic labelled count has zero proportion of the subgroup-count benchmark. -/
theorem HasSubquadraticExponent.div_benchmark_tendsto {f : ℕ → ℕ}
    (h : HasSubquadraticExponent f) :
    Tendsto (fun n => (f n : ℝ) / subgroupCountBenchmark n) atTop (𝓝 0) := by
  obtain ⟨B, hB, hf⟩ := h (1 / 64) (by norm_num)
  have hdec : Tendsto (fun n : ℕ => B / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    simpa only [div_eq_mul_inv, mul_zero] using hpow.const_mul B
  apply squeeze_zero' _ _ hdec
  · filter_upwards with n
    rw [← card_configuration_eq_benchmark]
    positivity
  · filter_upwards [eventually_ge_atTop 64] with n hn
    have hk : n ≤ 5 * (n / 4) := by omega
    have hkr : (n : ℝ) ≤ 5 * ((n / 4 : ℕ) : ℝ) := by exact_mod_cast hk
    have hsq := (sq_le_sq₀ (by positivity : 0 ≤ (n : ℝ)) (by positivity)).mpr hkr
    have hn' : (64 : ℝ) ≤ n := by exact_mod_cast hn
    have hexp : (1 / 64 : ℝ) * (n : ℝ) ^ 2 + n ≤ ((n / 4 : ℕ) : ℝ) ^ 2 := by
      nlinarith only [hsq, mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hn')]
    have hcard : (2 : ℝ) ^ ((n / 4) ^ 2) ≤ subgroupCountBenchmark n := by
      rw [← card_configuration_eq_benchmark]
      exact_mod_cast (show 2 ^ ((n / 4) ^ 2) ≤
          Nat.card (LabelledConfiguration (n / 2) (decide (n % 2 = 1))) by
        simpa only [Nat.div_div_eq_div_mul] using
          pow_le_configuration_card (n / 2) (decide (n % 2 = 1)))
    have hbudget : (2 : ℝ) ^ ((1 / 64 : ℝ) * (n : ℝ) ^ 2) * (2 : ℝ) ^ n ≤
        subgroupCountBenchmark n := calc
      _ = (2 : ℝ) ^ ((1 / 64 : ℝ) * (n : ℝ) ^ 2 + n) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ (((n / 4 : ℕ) : ℝ) ^ 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = (2 : ℝ) ^ ((n / 4) ^ 2) := by rw [← Nat.cast_pow, Real.rpow_natCast]
      _ ≤ subgroupCountBenchmark n := hcard
    have hpos : 0 < subgroupCountBenchmark n :=
      (by positivity : 0 < (2 : ℝ) ^ ((n / 4) ^ 2)).trans_le hcard
    rw [div_le_div_iff₀ hpos (by positivity)]
    calc
      (f n : ℝ) * (2 : ℝ) ^ n ≤ (B * (2 : ℝ) ^ ((1 / 64 : ℝ) * (n : ℝ) ^ 2)) * 2 ^ n :=
        mul_le_mul_of_nonneg_right (hf n) (by positivity)
      _ ≤ B * subgroupCountBenchmark n := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hbudget hB

/-- Permutation subgroups with at most two prime factors and rank within the
generator ceiling have zero limiting proportion of the subgroup-count benchmark. -/
theorem boundedRankBiprimeCount_div_benchmark_tendsto :
    Tendsto (fun n => (Nat.card {H // IsBoundedRankBiprime n H} : ℝ) / subgroupCountBenchmark n)
      atTop (𝓝 0) :=
  biprime_groups_within_generator_ceiling_subquadratic.div_benchmark_tendsto

end Erdos1162
