module

public import Erdos1162.InducedRepresentationGenerators
public import Erdos1162.PrimePowerDichotomy
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Sublinear generation from a primary Sylow bound

Suppose that for each `δ > 0` there is an `e` such that `v_p([G:H]) ≥ e` gives a generator bound of
`δ·dim V·[G:H]` for all subrepresentations of the representation induced from `V`, uniformly over
primes `p`, finite groups `G`, subgroups `H` and finite-dimensional `ZMod p` representations `V` of
`H`. Then for every `R` and `ε > 0`, `induced_uniform_eventually_small_of_primary` gives a bound of
`ε·s` generators for all sufficiently large indices `s`, uniformly when `p ≤ R` and `dim V ≤ R`.
-/

@[expose] public section

set_option autoImplicit false

open Filter

namespace Erdos1162

/-- A uniform primary Sylow bound and the coprime Sylow bound give sublinear generation for all
induced representations of bounded local dimension over bounded prime fields. -/
theorem induced_uniform_eventually_small_of_primary
    (hPrimarySmall : ∀ (δ : ℝ), 0 < δ → ∃ e : ℕ, 1 ≤ e ∧ ∀ {p : ℕ} [Fact p.Prime]
      {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module (ZMod p) V]
      [FiniteDimensional (ZMod p) V] (H : Subgroup G) (ρ : Representation (ZMod p) H V),
      e ≤ H.index.factorization p →
      ∃ B : ℕ, SubrepresentationsGeneratedByAtMost (Representation.ind H.subtype ρ) B ∧
        (B : ℝ) ≤ (Module.finrank (ZMod p) V : ℝ) * H.index * δ)
    (R : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime], p ≤ R →
      ∀ {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module (ZMod p) V]
      [FiniteDimensional (ZMod p) V] (H : Subgroup G) (ρ : Representation (ZMod p) H V),
      H.index = s → Module.finrank (ZMod p) V ≤ R →
      ∃ B : ℕ, SubrepresentationsGeneratedByAtMost (Representation.ind H.subtype ρ) B ∧
        (B : ℝ) ≤ ε * s := by
  let δ := ε / ((R : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have hRδ : (R : ℝ) * δ ≤ ε := by
    calc
      (R : ℝ) * δ ≤ ((R : ℝ) + 1) * δ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = ε := by rw [show δ = ε / ((R : ℝ) + 1) from rfl, ← mul_div_assoc,
        mul_div_cancel_left₀ ε (by positivity)]
  obtain ⟨e, _, he⟩ := hPrimarySmall δ hδ
  let M := ⌈((R : ℝ) + 1) / ε⌉₊
  have hceil : ((R : ℝ) + 1) / ε ≤ (M : ℝ) := Nat.le_ceil _
  have hMpos : 0 < (M : ℝ) := (by positivity : 0 < ((R : ℝ) + 1) / ε).trans_le hceil
  have hM : (R : ℝ) ≤ ε * (M : ℝ) := by
    rw [mul_comm]
    exact (le_add_of_nonneg_right zero_le_one).trans ((div_le_iff₀ hε).mp hceil)
  filter_upwards [eventually_large_valuation_or_other_prime_power R e M] with s hs
  intro p _ hp G V _ _ _ _ _ H ρ hindex hdim
  rcases hs p hp with hv | ⟨q, hq, hqp, hlarge⟩
  · have hv' : e ≤ H.index.factorization p := hindex ▸ hv
    obtain ⟨B, hgen, hB⟩ := he H ρ hv'
    refine ⟨B, hgen, ?_⟩
    rw [hindex] at hB
    calc
      (B : ℝ) ≤ (Module.finrank (ZMod p) V : ℝ) * s * δ := hB
      _ = ((Module.finrank (ZMod p) V : ℝ) * δ) * s := by rw [mul_right_comm]
      _ ≤ ((R : ℝ) * δ) * s := by gcongr
      _ ≤ ε * s := mul_le_mul_of_nonneg_right hRδ (Nat.cast_nonneg s)
  · let : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
    obtain ⟨B, hgen, hB⟩ := (exists_subrepresentationsGeneratedByAtMost_ind hqp.symm H ρ
      (Nat.ordProj_dvd H.index q)).imp fun _ h => h.symm
    rw [hindex] at hB
    have hcost : B * M ≤ R * s :=
      (Nat.mul_le_mul_left B hlarge).trans (hB.trans (Nat.mul_le_mul_right s hdim))
    refine ⟨B, hgen, le_of_mul_le_mul_right ?_ hMpos⟩
    calc
      (B : ℝ) * M ≤ (R : ℝ) * s := by exact_mod_cast hcost
      _ ≤ (ε * M) * s := mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg s)
      _ = (ε * s) * M := by rw [mul_right_comm]

/-- info: 'Erdos1162.induced_uniform_eventually_small_of_primary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms induced_uniform_eventually_small_of_primary

end Erdos1162
