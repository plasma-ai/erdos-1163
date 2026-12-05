module

public import Erdos1162.BinarySubspaceDimensionCount
public import Erdos1162.EvenCriticalRankIncidence
public import Erdos1162.QuadraticRelationSurjections
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted incidence of relation spaces and full subspaces

For `e : F₂^R ≃ W × ∏ V_i` and quadratic forms `q_i`, a relation space `B ≤ F₂^ι` and a subspace
`U ≤ F₂^R` are incident (`IsIncident`) when `U` maps onto every `V_i` and the forms `∑ r_i q_i` with
`r ∈ B` vanish on `U`; `weightedIncidenceSum` adds `2^(dim U · dim B)` over incident pairs with
`B ≠ 0`. When every `V_i` has dimension at least two and `q` has pullback multiplicity at most `M`,
`weightedIncidenceSum_le` bounds it by `4 ∑_k [R k]₂ ∑_{l ≥ 1} [|ι| l]₂ M^l/2^(kl)`, where `[m k]₂`
counts the `k`-dimensional subspaces of `F₂^m`; `weightedIncidenceSum_le_exceptionalIncidenceSum` is
the case `M = 2^16`.
-/

@[expose] public section

namespace Erdos1162

open Module

variable {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod 2) (V i)]

/-- The factor component `f_i : E → V_i` of a linear map `f : E → X × ∏_i V_i`: the map `f`
followed by the projection onto `∏_i V_i` and then onto `V_i`. -/
def factorComponent {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [AddCommGroup X]
    [Module (ZMod 2) X] (f : E →ₗ[ZMod 2] X × ((i : ι) → V i)) (i : ι) :
    E →ₗ[ZMod 2] V i :=
  (LinearMap.proj i).comp ((LinearMap.snd (ZMod 2) X ((i : ι) → V i)).comp f)

/-- The factor component `f_i` sends `y` to the `i`-th entry of the second component of
`f y`. -/
@[simp]
theorem factorComponent_apply {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [AddCommGroup X] [Module (ZMod 2) X] (f : E →ₗ[ZMod 2] X × ((i : ι) → V i)) (i : ι)
    (y : E) : factorComponent f i y = (f y).2 i :=
  rfl

variable [Fintype ι] {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]

/-- For a coordinate isomorphism `e : 𝔽₂^R → W × ∏_i V_i` and quadratic forms `q_i` on `V_i`,
a relation space `B ≤ 𝔽₂^ι` and a subspace `U ≤ 𝔽₂^R` are incident if `U` is full and `B`
vanishes on `U`. -/
structure IsIncident {R : ℕ} (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] W × ((i : ι) → V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i)) (B : Submodule (ZMod 2) (ι → ZMod 2))
    (U : Submodule (ZMod 2) (Fin R → ZMod 2)) : Prop where
  /-- `U` is full: for every factor `i`, the map `U → V_i`, `u ↦ e(u)_i`, is surjective. -/
  full : ∀ i, Function.Surjective fun u : U => (e u).2 i
  /-- `B` vanishes on `U`: `∑_i r_i q_i(e(u)_i) = 0` for every `r ∈ B` and every `u ∈ U`. -/
  vanishes : ∀ r ∈ B, ∀ u ∈ U, ∑ i, r i * q i ((e u).2 i) = 0

open Classical in
/-- The weighted incidence sum `I(e, q) = ∑_{0 ≠ B ≤ 𝔽₂^ι} ∑_{U ≤ 𝔽₂^R}
[B and U are incident] 2^(dim U · dim B)`. -/
noncomputable def weightedIncidenceSum {R : ℕ}
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] W × ((i : ι) → V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i)) : ℝ :=
  ∑ B : Submodule (ZMod 2) (ι → ZMod 2) with B ≠ ⊥, ∑ U : Submodule (ZMod 2) (Fin R → ZMod 2),
    if IsIncident e q B U then (2 : ℝ) ^ (finrank (ZMod 2) U * finrank (ZMod 2) B) else 0

/-- The weighted incidence sum is the double sum over the nonzero relation spaces and all
subspaces of `𝔽₂^R` of the incidence indicator times `2^(dim U · dim B)`, for any enumeration
of the subspaces and any decision of the conditions. -/
theorem weightedIncidenceSum_eq {R : ℕ} (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] W × ((i : ι) → V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i)) [Fintype (Submodule (ZMod 2) (ι → ZMod 2))]
    [Fintype (Submodule (ZMod 2) (Fin R → ZMod 2))]
    [DecidablePred fun B : Submodule (ZMod 2) (ι → ZMod 2) => B ≠ ⊥]
    [∀ B U, Decidable (IsIncident e q B U)] :
    weightedIncidenceSum e q =
      ∑ B : Submodule (ZMod 2) (ι → ZMod 2) with B ≠ ⊥,
        ∑ U : Submodule (ZMod 2) (Fin R → ZMod 2),
          if IsIncident e q B U then (2 : ℝ) ^ (finrank (ZMod 2) U * finrank (ZMod 2) B)
          else 0 := by
  unfold weightedIncidenceSum
  congr!

/-- For a relation space `B` of dimension `l`, the injective linear maps
`φ : 𝔽₂^k → 𝔽₂^R` whose image is incident to `B` number at most `M^l 2^(k (R - 2l))`:
`φ` is determined by the `W`-component of `e ∘ φ` and its factor components, which form a
surjection tuple with vanishing combined forms. -/
private theorem natCard_injective_incident_le [FiniteDimensional (ZMod 2) W]
    [∀ i, FiniteDimensional (ZMod 2) (V i)] {R : ℕ}
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] W × ((i : ι) → V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i)) (hV : ∀ i, 2 ≤ finrank (ZMod 2) (V i)) {M : ℕ}
    (hM : ∀ k, PullbackMultiplicityAtMost q M (Fin k → ZMod 2))
    (hR : finrank (ZMod 2) W + ∑ i, finrank (ZMod 2) (V i) = R)
    (B : Submodule (ZMod 2) (ι → ZMod 2)) (k : ℕ) :
    Nat.card {φ : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin R → ZMod 2) //
      Function.Injective φ ∧ IsIncident e q B (LinearMap.range φ)} ≤
        M ^ finrank (ZMod 2) B * 2 ^ (k * (R - 2 * finrank (ZMod 2) B)) := by
  let T := surjectionTuples (Fin k → ZMod 2) B q fun _ => 0
  let encode (φ : {φ : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin R → ZMod 2) //
      Function.Injective φ ∧ IsIncident e q B (LinearMap.range φ)}) :
      ((Fin k → ZMod 2) →ₗ[ZMod 2] W) × T :=
    ((LinearMap.fst (ZMod 2) W ((i : ι) → V i)).comp (e.toLinearMap.comp φ.1),
      ⟨factorComponent (e.toLinearMap.comp φ.1), fun i y => by
        obtain ⟨⟨u, hu⟩, hu'⟩ := φ.2.2.full i y
        obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hu
        exact ⟨x, by simpa using hu'⟩,
      fun b => by
        ext x
        simpa using φ.2.2.vanishes b b.2 (φ.1 x) (LinearMap.mem_range_self φ.1 x)⟩)
  have hencode : Function.Injective encode := by
    intro φ ψ h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun p => p.2.1) h
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply e.injective
    apply Prod.ext
    · simpa [encode] using LinearMap.congr_fun h₁ x
    · funext i
      simpa [encode] using LinearMap.congr_fun (congrFun h₂ i) x
  have : Finite ((Fin k → ZMod 2) →ₗ[ZMod 2] W) := Module.finite_of_finite (ZMod 2)
  have h2l : 2 * finrank (ZMod 2) B ≤ ∑ i, finrank (ZMod 2) (V i) :=
    two_mul_finrank_relation_le_sum_finrank B hV
  have hT := natCard_surjectionTuples_le hV B q (fun _ => 0) (hM k)
  rw [finrank_fin_fun] at hT
  calc
    _ ≤ Nat.card (((Fin k → ZMod 2) →ₗ[ZMod 2] W) × T) :=
      Nat.card_le_card_of_injective encode hencode
    _ = 2 ^ (k * finrank (ZMod 2) W) * Nat.card T := by
      rw [Nat.card_prod, natCard_linearMap, finrank_fin_fun]
    _ ≤ 2 ^ (k * finrank (ZMod 2) W) * (M ^ finrank (ZMod 2) B *
        2 ^ (k * (∑ i, finrank (ZMod 2) (V i) - 2 * finrank (ZMod 2) B))) :=
      Nat.mul_le_mul_left _ hT
    _ = M ^ finrank (ZMod 2) B * 2 ^ (k * (R - 2 * finrank (ZMod 2) B)) := by
      rw [← hR, Nat.add_sub_assoc h2l, mul_add, pow_add]
      ring

/-- For a relation space `B` of dimension `l`, the inner incidence sum
`∑_U [B and U are incident] 2^(dim U · l)` is at most `∑_{k=0}^{R} 4 [R k]₂ M^l / 2^(k l)`. -/
private theorem sum_incident_le [FiniteDimensional (ZMod 2) W]
    [∀ i, FiniteDimensional (ZMod 2) (V i)] {R : ℕ}
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] W × ((i : ι) → V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i)) (hV : ∀ i, 2 ≤ finrank (ZMod 2) (V i)) {M : ℕ}
    (hM : ∀ k, PullbackMultiplicityAtMost q M (Fin k → ZMod 2))
    (hR : finrank (ZMod 2) W + ∑ i, finrank (ZMod 2) (V i) = R)
    (B : Submodule (ZMod 2) (ι → ZMod 2)) [Fintype (Submodule (ZMod 2) (Fin R → ZMod 2))]
    [∀ U, Decidable (IsIncident e q B U)] :
    ∑ U : Submodule (ZMod 2) (Fin R → ZMod 2),
        (if IsIncident e q B U then (2 : ℝ) ^ (finrank (ZMod 2) U * finrank (ZMod 2) B)
        else 0) ≤
      ∑ k ∈ Finset.range (R + 1), 4 * (binaryRankCount R k : ℝ) *
        (M : ℝ) ^ finrank (ZMod 2) B / 2 ^ (k * finrank (ZMod 2) B) := by
  set l := finrank (ZMod 2) B
  obtain ⟨m, hm⟩ : ∃ m, R = 2 * l + m := by
    have := two_mul_finrank_relation_le_sum_finrank B hV
    exact ⟨R - 2 * l, by omega⟩
  rw [sum_ite_finrank_eq_sum_range (IsIncident e q B) fun d => (2 : ℝ) ^ (d * l)]
  apply Finset.sum_le_sum
  intro k hk
  have hkR : k ≤ R := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hX : (Nat.card {φ : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin R → ZMod 2) //
      Function.Injective φ ∧ IsIncident e q B (LinearMap.range φ)} : ℝ) ≤
        (M : ℝ) ^ l * 2 ^ (k * m) := by
    have h := natCard_injective_incident_le e q hV hM hR B k
    rw [show R - 2 * l = m by omega] at h
    exact_mod_cast h
  have hY := natCard_finrank_le_of_natCard_injective_le hkR (IsIncident e q B) _ hX
  have hpow : (2 : ℝ) ^ (R * k) = 2 ^ (k * m) * 2 ^ (k * l) * 2 ^ (k * l) := by
    rw [← pow_add, ← pow_add, hm]
    ring_nf
  calc
    _ ≤ 4 * binaryRankCount R k * ((M : ℝ) ^ l * 2 ^ (k * m)) / 2 ^ (R * k) * 2 ^ (k * l) :=
      mul_le_mul_of_nonneg_right hY (by positivity)
    _ = 4 * (binaryRankCount R k : ℝ) * (M : ℝ) ^ l / 2 ^ (k * l) := by
      rw [hpow]
      field_simp

/-- The weighted incidence bound: if every `V_i` has dimension at least two and `q` has pullback
multiplicity at most `M` on `𝔽₂^k` for every `k`, then
`I(e, q) ≤ 4 ∑_{k=0}^{R} [R k]₂ ∑_{l=1}^{|ι|} [|ι| l]₂ M^l / 2^(k l)`. -/
theorem weightedIncidenceSum_le [FiniteDimensional (ZMod 2) W]
    [∀ i, FiniteDimensional (ZMod 2) (V i)] {R : ℕ}
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] W × ((i : ι) → V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i)) (hV : ∀ i, 2 ≤ finrank (ZMod 2) (V i)) {M : ℕ}
    (hM : ∀ k, PullbackMultiplicityAtMost q M (Fin k → ZMod 2)) :
    weightedIncidenceSum e q ≤
      4 * ∑ k ∈ Finset.range (R + 1), (binaryRankCount R k : ℝ) *
        ∑ l ∈ Finset.Icc 1 (Fintype.card ι),
          (binaryRankCount (Fintype.card ι) l : ℝ) * (M : ℝ) ^ l / (2 : ℝ) ^ (k * l) := by
  classical
  have hR : finrank (ZMod 2) W + ∑ i, finrank (ZMod 2) (V i) = R := by
    rw [← Module.finrank_pi_fintype, ← Module.finrank_prod, ← e.finrank_eq, finrank_fin_fun]
  let f (l : ℕ) : ℝ := ∑ k ∈ Finset.range (R + 1),
    4 * (binaryRankCount R k : ℝ) * (M : ℝ) ^ l / 2 ^ (k * l)
  -- no nonzero relation space has dimension zero
  have hzero :
      Nat.card {B : Submodule (ZMod 2) (ι → ZMod 2) // finrank (ZMod 2) B = 0 ∧ B ≠ ⊥} = 0 :=
    have : IsEmpty {B : Submodule (ZMod 2) (ι → ZMod 2) // finrank (ZMod 2) B = 0 ∧ B ≠ ⊥} :=
      ⟨fun B => B.2.2 (Submodule.finrank_eq_zero.mp B.2.1)⟩
    Nat.card_of_isEmpty
  have hcard (l : ℕ) :
      Nat.card {B : Submodule (ZMod 2) (ι → ZMod 2) // finrank (ZMod 2) B = l + 1 ∧ B ≠ ⊥} =
        binaryRankCount (Fintype.card ι) (l + 1) := by
    rw [← natCard_finrank_eq_binaryRankCount]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun B =>
      and_iff_left_of_imp fun hB hbot => by rw [hbot, finrank_bot] at hB; omega)
  calc
    weightedIncidenceSum e q = ∑ B : Submodule (ZMod 2) (ι → ZMod 2) with B ≠ ⊥,
        ∑ U : Submodule (ZMod 2) (Fin R → ZMod 2),
          if IsIncident e q B U then (2 : ℝ) ^ (finrank (ZMod 2) U * finrank (ZMod 2) B)
          else 0 := weightedIncidenceSum_eq e q
    _ ≤ ∑ B : Submodule (ZMod 2) (ι → ZMod 2) with B ≠ ⊥, f (finrank (ZMod 2) B) :=
      Finset.sum_le_sum fun B _ => sum_incident_le e q hV hM hR B
    _ = ∑ l ∈ Finset.range (Fintype.card ι + 1),
        (Nat.card {B : Submodule (ZMod 2) (ι → ZMod 2) //
          finrank (ZMod 2) B = l ∧ B ≠ ⊥} : ℝ) * f l := by
      rw [Finset.sum_filter]
      exact sum_ite_finrank_eq_sum_range_of_finrank_le
        (fun B => (Submodule.finrank_le B).trans (finrank_fintype_fun_eq_card (ZMod 2)).le) _ f
    _ = ∑ l ∈ Finset.Icc 1 (Fintype.card ι), (binaryRankCount (Fintype.card ι) l : ℝ) * f l := by
      rw [Finset.sum_range_succ', hzero, Nat.cast_zero, zero_mul, add_zero,
        ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      apply Finset.sum_congr rfl
      intro l _
      rw [hcard, Nat.add_comm 1 l]
    _ = _ := by
      simp only [f, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring

/-- The weighted incidence bound with pullback multiplicity at most `2^16`:
`I(e, q) ≤ 4 Σ(R, |ι|)`, with `Σ` the exceptional incidence sum. -/
theorem weightedIncidenceSum_le_exceptionalIncidenceSum [FiniteDimensional (ZMod 2) W]
    [∀ i, FiniteDimensional (ZMod 2) (V i)] {R : ℕ}
    (e : (Fin R → ZMod 2) ≃ₗ[ZMod 2] W × ((i : ι) → V i))
    (q : ∀ i, QuadraticForm (ZMod 2) (V i)) (hV : ∀ i, 2 ≤ finrank (ZMod 2) (V i))
    (hM : ∀ k, PullbackMultiplicityAtMost q (2 ^ 16) (Fin k → ZMod 2)) :
    weightedIncidenceSum e q ≤ 4 * exceptionalIncidenceSum R (Fintype.card ι) := by
  have h := weightedIncidenceSum_le e q hV hM
  simp only [Nat.cast_pow, Nat.cast_ofNat] at h
  unfold exceptionalIncidenceSum
  exact h

end Erdos1162
