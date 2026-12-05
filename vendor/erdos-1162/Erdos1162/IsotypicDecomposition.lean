module

public import Erdos1162.IsotypicConstituents
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card

/-!
# The isotypic decomposition of a finite semisimple module

A finite semisimple module `M` is the direct sum of its isotypic components, and a choice of
constituents identifies each component `c` with the power `S_c^{e_c}` of its constituent, with
exponent the multiplicity `e_c`. Hence `M ≅ ∏_c S_c^{e_c}` (`IsotypicConstituents.linearEquivPi`),
`|M| = ∏_c |S_c|^{e_c}`, and `Ω(|M|) = ∑_c e_c Ω(|S_c|)`, where `Ω` counts prime factors with
multiplicity.

Each constituent has at least two elements, so `Ω(|S_c|) ≥ 1`. Consequently, if `Ω(|M|) ≤ a` and
`t = ⌊√a⌋`, at most `t` isotypic components have multiplicity greater than `t`.
-/

@[expose] public section

open scoped ArithmeticFunction.Omega

namespace Erdos1162

/-- `Ω` of a finite product of nonzero natural numbers is the sum of their values of `Ω`. -/
theorem cardFactors_prod_eq_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ}
    (hf : ∀ i ∈ s, f i ≠ 0) : Ω (∏ i ∈ s, f i) = ∑ i ∈ s, Ω (f i) := by
  have h0 : (s.val.map f).prod ≠ 0 := by
    rw [← Finset.prod_eq_multiset_prod]
    exact Finset.prod_ne_zero_iff.mpr hf
  rw [Finset.prod_eq_multiset_prod, ArithmeticFunction.cardFactors_multiset_prod h0,
    Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

namespace IsotypicConstituents

/-- A finite semisimple module is isomorphic to the product, over its isotypic components `c`, of
the powers `S_c^{e_c}` of the chosen constituents, with exponents the multiplicities. -/
noncomputable def linearEquivPi [Finite M] [IsSemisimpleModule R M]
    (κ : IsotypicConstituents R M) :
    M ≃ₗ[R] ∀ c : isotypicComponents R M, Fin (isotypicMultiplicity c) → κ.constituent c :=
  haveI := Classical.decEq (isotypicComponents R M)
  haveI := Fintype.ofFinite (isotypicComponents R M)
  (LinearEquiv.ofBijective
      (DirectSum.coeLinearMap fun c : isotypicComponents R M => (c : Submodule R M))
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
        ((sSupIndep_iff _).mp (sSupIndep_isotypicComponents R M))
        (by rw [← sSup_eq_iSup', sSup_isotypicComponents]))).symm.trans
    ((DirectSum.linearEquivFunOnFintype R _ _).trans (LinearEquiv.piCongrRight κ.linearEquiv))

variable [Finite M] [IsSemisimpleModule R M] [Fintype (isotypicComponents R M)]

/-- The order of a finite semisimple module is `|M| = ∏_c |S_c|^{e_c}`, over its isotypic
components `c` with constituents `S_c` and multiplicities `e_c`. -/
theorem card_eq_prod_card_constituent_pow (κ : IsotypicConstituents R M) :
    Nat.card M = ∏ c, Nat.card (κ.constituent c) ^ isotypicMultiplicity c := by
  rw [Nat.card_congr κ.linearEquivPi.toEquiv, Nat.card_pi]
  simp [Nat.card_fun]

/-- The number of prime factors of the order of a finite semisimple module is
`Ω(|M|) = ∑_c e_c Ω(|S_c|)`, over its isotypic components `c` with constituents `S_c` and
multiplicities `e_c`. -/
theorem cardFactors_card_eq_sum (κ : IsotypicConstituents R M) :
    Ω (Nat.card M) = ∑ c, isotypicMultiplicity c * Ω (Nat.card (κ.constituent c)) := by
  rw [κ.card_eq_prod_card_constituent_pow,
    cardFactors_prod_eq_sum _ fun c _ => pow_ne_zero _ Nat.card_pos.ne']
  simp [ArithmeticFunction.cardFactors_pow]

end IsotypicConstituents

variable (R M) in
/-- If the order of a finite semisimple module has at most `a` prime factors, counted with
multiplicity, then at most `⌊√a⌋` isotypic components have multiplicity greater than `⌊√a⌋`. -/
theorem ncard_largeMultiplicityComponents_le_sqrt [Finite M] [IsSemisimpleModule R M] {a : ℕ}
    (ha : Ω (Nat.card M) ≤ a) :
    (largeMultiplicityComponents R M (Nat.sqrt a)).ncard ≤ Nat.sqrt a := by
  classical
  obtain ⟨κ⟩ := nonempty_isotypicConstituents R M
  have := Fintype.ofFinite (isotypicComponents R M)
  set t := Nat.sqrt a
  set s := Finset.univ.filter fun c : isotypicComponents R M => t < isotypicMultiplicity c
  have hs : largeMultiplicityComponents R M t = s := by
    ext c
    simp [s, largeMultiplicityComponents]
  have hsum : s.card * (t + 1) ≤ a := by
    refine le_trans ?_ ha
    rw [κ.cardFactors_card_eq_sum]
    calc s.card * (t + 1) = ∑ c ∈ s, (t + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ c ∈ s, isotypicMultiplicity c * Ω (Nat.card (κ.constituent c)) := by
          refine Finset.sum_le_sum fun c hc => ?_
          have h₁ : t + 1 ≤ isotypicMultiplicity c := (Finset.mem_filter.mp hc).2
          have := IsSimpleModule.nontrivial R (κ.constituent c)
          have h₂ : 1 ≤ Ω (Nat.card (κ.constituent c)) :=
            ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr Finite.one_lt_card
          simpa using Nat.mul_le_mul h₁ h₂
      _ ≤ ∑ c, isotypicMultiplicity c * Ω (Nat.card (κ.constituent c)) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hlt : s.card * (t + 1) < (t + 1) * (t + 1) :=
    hsum.trans_lt (by simpa [sq] using Nat.lt_succ_sqrt' a)
  rw [hs, Set.ncard_coe_finset]
  exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt)

end Erdos1162
