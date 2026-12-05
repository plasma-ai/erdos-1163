module

public import Erdos1162.FullMixedSubspaces
public import Erdos1162.CyclicFourMixedRankBudget
import Erdos1162.QuadraticRelationIncidence
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Incidence sum for mixed cyclic-four profiles

Over `K = ZMod 2`, let `d` be the ambient image dimension, `a` the number of cyclic-four coordinates
and `m` the number of quadratic blocks. `mixedCyclicFourIncidence_eq_byRank` regroups the weighted
incidence by image rank and the rank of the projected quadratic relations. If `a > 0`, `2m ≤ d-a`,
each quadratic block has dimension at least two and pullback multiplicities are at most `2^16` in
every source dimension, `mixedCyclicFourIncidence_le` bounds the incidence by
`64·|Sub(K^a)|·(d+1)(m+1)·2^{92-(d+a)/2}·|Sub(K^{d+a})|`.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace Erdos1162

attribute [local instance] Fintype.ofFinite

variable {a d : ℕ} {W ι : Type} [Fintype ι] [AddCommGroup W] [Module (ZMod 2) W]
  [FiniteDimensional (ZMod 2) W] [Finite W]
  {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod 2) (V i)]
  [∀ i, FiniteDimensional (ZMod 2) (V i)] [∀ i, Finite (V i)]

local notation "K" => ZMod 2
local notation "A" => (Fin a → K)

/-- The actual mixed square incidences weighted by all lifts over the
recorded kernel and quotient image. -/
def mixedCyclicFourIncidence
    (e : (Fin d → K) ≃ₗ[K] ((W × A) × ∀ i, V i))
    (q : ∀ i, QuadraticForm K (V i)) : ℝ :=
  ∑ L : Submodule K (A × (ι → K)), ∑ U : Submodule K (Fin d → K),
    if IsFullMixedSubspace e q L U then
      (2 : ℝ)^(Module.finrank K U * Module.finrank K L) else 0

private theorem mixed_relation_sum_by_rank
    (f : Submodule K (A × (ι → K)) → ℝ) :
    ∑ L, f L = ∑ j : Fin (Fintype.card ι+1),
      ∑ L : {L : Submodule K (A × (ι → K)) //
        Module.finrank K (binaryProductProjectRight L) = j.val}, f L.val := by
  let rank : Submodule K (A × (ι → K)) → Fin (Fintype.card ι+1) := fun L =>
    ⟨Module.finrank K (binaryProductProjectRight L),Nat.lt_succ_of_le
      (by simpa only [Module.finrank_pi] using (binaryProductProjectRight L).finrank_le)⟩
  calc
    _ = ∑ j, ∑ L : {L // rank L = j}, f L.val := (Fintype.sum_fiberwise rank f).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      let h : {L // rank L = j} ≃ {L : Submodule K (A × (ι → K)) //
          Module.finrank K (binaryProductProjectRight L) = j.val} :=
        Equiv.subtypeEquivRight fun _ => Fin.ext_iff
      exact Fintype.sum_equiv h _ _ (fun _ => rfl)

omit [FiniteDimensional K W] [Finite W]
  [∀ i, FiniteDimensional K (V i)] [∀ i, Finite (V i)] in
/-- The exact mixed incidence sum groups by image rank and by the rank of
only the right projection of the relation space. -/
theorem mixedCyclicFourIncidence_eq_byRank
    (e : (Fin d → K) ≃ₗ[K] ((W × A) × ∀ i, V i))
    (q : ∀ i, QuadraticForm K (V i)) :
    mixedCyclicFourIncidence e q = ∑ j : Fin (Fintype.card ι+1), ∑ k ∈ Finset.range (d+1),
      ∑ L : {L : Submodule K (A × (ι → K)) //
        Module.finrank K (binaryProductProjectRight L) = j.val},
        (Nat.card {U : Submodule K (Fin d → K) //
          Module.finrank K U = k ∧ IsFullMixedSubspace e q L.val U} : ℝ) *
          (2 : ℝ)^(k*Module.finrank K L.val) := by
  unfold mixedCyclicFourIncidence
  rw [mixed_relation_sum_by_rank]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = ∑ L : {L : Submodule K (A × (ι → K)) //
        Module.finrank K (binaryProductProjectRight L) = j.val}, ∑ k ∈ Finset.range (d+1),
        (Nat.card {U : Submodule K (Fin d → K) //
          Module.finrank K U = k ∧ IsFullMixedSubspace e q L.val U} : ℝ) *
          (2 : ℝ)^(k*Module.finrank K L.val) := by
      apply Finset.sum_congr rfl
      intro L _
      exact sum_ite_finrank_eq_sum_range _ fun k => (2 : ℝ)^(k*Module.finrank K L.val)
    _ = _ := Finset.sum_comm

omit [Finite W] [∀ i, Finite (V i)] in
/-- Full mixed profiles have an exponential rank gap before any choice of
point supports. The number of pure light relation spaces is kept explicit. -/
theorem mixedCyclicFourIncidence_le (ha : 0 < a)
    (hc : 2*Fintype.card ι ≤ d-a)
    (e : (Fin d → K) ≃ₗ[K] ((W × A) × ∀ i, V i))
    (q : ∀ i, QuadraticForm K (V i))
    (hv : ∀ i, 2 ≤ Module.finrank K (V i))
    (hM : ∀ k : ℕ, PullbackMultiplicityAtMost q (2^16) (Fin k → K)) :
    mixedCyclicFourIncidence e q ≤
      64*(Nat.card (Submodule K A) : ℝ)*(d+1)*(Fintype.card ι+1)*
        (2 : ℝ)^(92-(d+a : ℝ)/2)*Nat.card (Submodule K (Fin (d+a) → K)) := by
  let c := Fintype.card ι
  let t := Nat.card (Submodule K A)
  let m : ℝ := (2 : ℝ)^(92-(d+a : ℝ)/2)*Nat.card (Submodule K (Fin (d+a) → K))
  have had : a ≤ d := by
    have he : Module.finrank K W + a + ∑ i, Module.finrank K (V i) = d := by
      simpa only [Module.finrank_pi, Fintype.card_fin, Module.finrank_prod,
        Module.finrank_pi_fintype] using e.finrank_eq.symm
    omega
  have hterm (j k : ℕ) (hj : j ≤ c) (hk : k ≤ d) :
      (∑ L : {L : Submodule K (A × (ι → K)) //
        Module.finrank K (binaryProductProjectRight L) = j},
        (Nat.card {U : Submodule K (Fin d → K) //
          Module.finrank K U = k ∧ IsFullMixedSubspace e q L.val U} : ℝ) *
          (2 : ℝ)^(k*Module.finrank K L.val)) ≤ 64*(t : ℝ)*m := by
    let B := {L : Submodule K (A × (ι → K)) //
      Module.finrank K (binaryProductProjectRight L) = j}
    let w : ℝ := 4*(binaryRankCount d k : ℝ)*((2^16 : ℕ) : ℝ)^j*
      (2 : ℝ)^(k*(a-1))/(2 : ℝ)^(k*j)
    have hB : (Nat.card B : ℝ) ≤ (t : ℝ)*(binaryRankCount c j : ℝ)*(2 : ℝ)^(a*j) := by
      exact_mod_cast card_binaryProductRelations_atRightRank_le_fintype a j ι
    have h₁ : (binaryRankCount d k : ℝ) ≤ 4*(2 : ℝ)^((d-k)*k) := by
      exact_mod_cast binaryRankCount_le_four_mul_pow d k
    let E : ℝ := (k : ℝ)*(((d-a : ℕ) : ℝ)+a-2*j+((a-1 : ℕ) : ℝ)+j-k)+(j : ℝ)*(a+16)
    have hE : E = (k : ℝ)*(d+a-1-k-j)+(j : ℝ)*(a+16) := by
      dsimp only [E]
      rw [Nat.cast_sub had, Nat.cast_sub (Nat.succ_le_iff.mpr ha)]
      push_cast
      ring
    have hnum : (binaryRankCount c j : ℝ)*(2 : ℝ)^E ≤ 4*m := by
      have hh := cyclicFour_mixedRankTerm_le (d-a) a c k (a-1) j hc (by omega) hj
      have hN : d-a+2*a = d+a := by omega
      rw [hN] at hh
      have hr : (((d-a : ℕ) : ℝ)+2*a) = (d+a : ℝ) := by
        rw [Nat.cast_sub had]
        ring
      rw [hr] at hh
      simpa only [E,m,mul_assoc] using hh
    calc
      _ ≤ ∑ _L : B, w := by
        apply Finset.sum_le_sum
        intro L _
        simpa only [w,L.property] using
          natCard_isFullMixedSubspace_mul_le e q hv ha L.val hk (M := _) (hM k)
      _ = (Nat.card B : ℝ)*w := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
      _ ≤ ((t : ℝ)*(binaryRankCount c j : ℝ)*(2 : ℝ)^(a*j))*w :=
        mul_le_mul_of_nonneg_right hB (by positivity)
      _ ≤ ((t : ℝ)*(binaryRankCount c j : ℝ)*(2 : ℝ)^(a*j)) *
          (4*(4*(2 : ℝ)^((d-k)*k))*((2^16 : ℕ) : ℝ)^j*
            (2 : ℝ)^(k*(a-1))/(2 : ℝ)^(k*j)) := by
        dsimp only [w]
        gcongr
      _ = 16*(t : ℝ)*((binaryRankCount c j : ℝ)*(2 : ℝ)^E) := by
        rw [hE]
        have h16 : ((2^16 : ℕ) : ℝ)^j = (2 : ℝ)^(16*(j : ℝ)) := by
          rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← Real.rpow_natCast,Nat.cast_mul,Nat.cast_ofNat]
        rw [h16,← Real.rpow_natCast (2 : ℝ) (a*j),← Real.rpow_natCast (2 : ℝ) ((d-k)*k),
          ← Real.rpow_natCast (2 : ℝ) (k*(a-1)),← Real.rpow_natCast (2 : ℝ) (k*j)]
        simp only [Nat.cast_mul,Nat.cast_sub hk,Nat.cast_sub (Nat.succ_le_iff.mpr ha),Nat.cast_one]
        rw [show (k : ℝ)*(d+a-1-k-j)+(j : ℝ)*(a+16) =
          (a : ℝ)*j+((d-k : ℝ)*k)+16*j+(k : ℝ)*(a-1)-k*j by ring]
        rw [Real.rpow_sub (by positivity),Real.rpow_add (by positivity),
          Real.rpow_add (by positivity),Real.rpow_add (by positivity)]
        ring
      _ ≤ 16*(t : ℝ)*(4*m) := mul_le_mul_of_nonneg_left hnum (by positivity)
      _ = _ := by ring
  rw [mixedCyclicFourIncidence_eq_byRank]
  calc
    _ ≤ ∑ j : Fin (c+1), ∑ k ∈ Finset.range (d+1), 64*(t : ℝ)*m := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k hk
      exact hterm j k (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_range,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_add,Nat.cast_one,m,t,c]
      ring

/-- info: 'Erdos1162.mixedCyclicFourIncidence_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixedCyclicFourIncidence_le

end Erdos1162
