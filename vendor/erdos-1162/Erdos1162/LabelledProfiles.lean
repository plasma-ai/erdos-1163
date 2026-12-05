module

public import Erdos1162.OrbitLabellings
public import Erdos1162.OrbitNormalizers
public import Erdos1162.OrderComparison
public import Erdos1162.ProfileWeights
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.SetLike.Fintype
import Mathlib.Tactic.FieldSimp

/-!
# Labelled configurations and the Poisson profile law

Defines `profileMultiplicity`, the labellings `ProfileLayout` and the configurations
`LabelledConfiguration R ε`, each consisting of a labelled layout and a binary subspace. For
`r > 0`, `labelledConfiguration_probability` identifies the uniform profile and subspace law with
the normalized weights `tiltedProfileMass r ε p` on the rank fibre and an independent uniform binary
subspace. `labelledConfiguration_probability_le` transfers a bound valid for every profile and
layout to the uniform configuration law.
-/

@[expose] public section

open scoped NNReal

namespace Erdos1162

/-- Multiplicities of the dihedral, Klein, two-point, eight-point, three-point
and fixed-point orbits. -/
def profileMultiplicity (ε : Bool) (p : OrbitProfile) : Fin 6 → ℕ :=
  ![p.1.1.1.1, p.1.1.1.2, p.1.1.2, p.1.2, p.2.toNat, ε.toNat - p.2.toNat]

/-- Distinct labellings of a profile on a set of numbered points. -/
abbrev ProfileLayout (ε : Bool) (p : OrbitProfile) :=
  OrbitLayout (profileMultiplicity ε p) profileOrbitDegree profileOrbitNormalizer

/-- A labelled orbit layout together with a subspace of its binary quotient. -/
abbrev LabelledConfiguration (R : ℕ) (ε : Bool) :=
  Σ p : ↥(profileFiber R ε), ProfileLayout ε p.val × Submodule (ZMod 2) (Fin R → ZMod 2)

instance (R : ℕ) (ε : Bool) : Nonempty (LabelledConfiguration R ε) := by
  let p : OrbitProfile := ((((0, 0), R), 0), false)
  have hp : p ∈ profileFiber R ε := by simp [p, profileRank, lightDegree]
  exact ⟨⟨⟨p, hp⟩, QuotientGroup.mk (1 : Equiv.Perm (OrbitPositions (profileMultiplicity ε p) profileOrbitDegree)), ⊥⟩⟩

theorem card_profileLayout {R : ℕ} {ε : Bool} {p : OrbitProfile}
    (hp : p ∈ profileFiber R ε) :
    (Nat.card (ProfileLayout ε p) : ℝ) = (2 * R + ε.toNat).factorial * profileWeight p := by
  obtain ⟨hs, hR⟩ := mem_profileFiber.mp hp
  have hd (i : Fin 6) : 0 < profileOrbitDegree i := by fin_cases i <;> decide
  have hc := card_orbitLayout_mul (profileMultiplicity ε p) profileOrbitDegree profileOrbitNormalizer hd
  have hsize : (∑ i, profileMultiplicity ε p i * profileOrbitDegree i) = 2 * R + ε.toNat := by
    rcases p with ⟨⟨⟨⟨b,v⟩,a⟩,e⟩,s⟩
    cases ε <;> cases s <;> simp_all [Fin.sum_univ_succ, profileMultiplicity, profileOrbitDegree,
      profileRank, lightDegree] <;> omega
  rw [hsize] at hc
  simp_rw [card_profileOrbitNormalizer] at hc
  rcases p with ⟨⟨⟨⟨b,v⟩,a⟩,e⟩,s⟩
  cases ε <;> cases s <;> simp_all only [Bool.false_eq_true, imp_false, not_true_eq_false,
    Bool.toNat_false, Bool.toNat_true, profileMultiplicity, Fin.prod_univ_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Nat.sub_self, Nat.sub_zero, Nat.factorial_zero,
    Nat.factorial_one, pow_zero, pow_one, mul_one, one_mul]
  all_goals
    rw [← hc]
    simp [profileWeight, orbitWeight]
    field_simp
    rfl

/-- Under uniform sampling of a labelled configuration and an auxiliary finite choice,
the mass of a profile is proportional to the size of its labelling fibre. -/
private theorem uniformFraction_labelled {I U : Type*} [Fintype I] [Finite U] [Nonempty U]
    {L : I → Type*} [∀ i, Finite (L i)] {c : ℝ} (hc : c ≠ 0)
    (w : I → ℝ) (hw : ∀ i, (Nat.card (L i) : ℝ) = c * w i) (P : I → U → Prop) :
    uniformFraction (fun x : Σ i, L i × U => P x.1 x.2.2) =
      (∑ i, w i * uniformFraction (P i)) / ∑ i, w i := by
  classical
  let e : {x : Σ i, L i × U // P x.1 x.2.2} ≃ Σ i, L i × {u // P i u} :=
    ⟨fun x => ⟨x.val.1, x.val.2.1, x.val.2.2, x.property⟩,
     fun ⟨i, l, u⟩ => ⟨⟨i, l, u.1⟩, u.2⟩, fun _ => rfl, fun _ => rfl⟩
  unfold uniformFraction
  rw [Nat.card_congr e, Nat.card_sigma, Nat.card_sigma]
  simp only [Nat.card_prod, Nat.cast_sum, Nat.cast_mul, hw]
  simp_rw [mul_assoc, ← Finset.mul_sum, ← mul_div_assoc, ← Finset.sum_div, ← Finset.sum_mul]
  field_simp [hc, show (Nat.card U : ℝ) ≠ 0 by exact_mod_cast Nat.card_pos.ne']

/-- Uniform labelled configurations give the rank-conditioned Poisson profile law
with an independent uniform binary subspace. -/
theorem labelledConfiguration_probability (r : ℝ≥0) (hr : 0 < r) (ε : Bool) (R : ℕ)
    (P : OrbitProfile → Submodule (ZMod 2) (Fin R → ZMod 2) → Prop) :
    uniformFraction (fun x : LabelledConfiguration R ε => P x.1.val x.2.2) =
      (∑ p ∈ profileFiber R ε, tiltedProfileMass r ε p * uniformFraction (P p)) /
        (∑ p ∈ profileFiber R ε, tiltedProfileMass r ε p) := by
  classical
  rw [profile_conditional_expectation r hr]
  rw [← Finset.sum_coe_sort (profileFiber R ε) (fun p => profileWeight p * uniformFraction (P p)),
    ← Finset.sum_coe_sort (profileFiber R ε) profileWeight]
  exact uniformFraction_labelled
    (L := fun p : ↥(profileFiber R ε) => ProfileLayout ε p.val)
    (c := ((2 * R + ε.toNat).factorial : ℝ)) (by positivity)
    (fun p => profileWeight p.val) (fun p => card_profileLayout p.property) (fun p => P p.val)

/-- A bound for every fixed labelled layout also holds after sampling the layout uniformly. -/
theorem labelledConfiguration_probability_le (ε : Bool) (R : ℕ)
    (P : (p : ↥(profileFiber R ε)) → ProfileLayout ε p.val →
      Submodule (ZMod 2) (Fin R → ZMod 2) → Prop) {δ : ℝ}
    (hP : ∀ p l, uniformFraction (P p l) ≤ δ) :
    uniformFraction (fun x : LabelledConfiguration R ε => P x.1 x.2.1 x.2.2) ≤ δ := by
  classical
  let U := Submodule (ZMod 2) (Fin R → ZMod 2)
  let L := fun p : ↥(profileFiber R ε) => ProfileLayout ε p.val
  let (p : ↥(profileFiber R ε)) : Fintype (L p) := Fintype.ofFinite _
  have hU : (0 : ℝ) < Nat.card U := by exact_mod_cast Nat.card_pos
  have hC : (0 : ℝ) < Nat.card (LabelledConfiguration R ε) := by exact_mod_cast Nat.card_pos
  let e : {x : LabelledConfiguration R ε // P x.1 x.2.1 x.2.2} ≃
      Σ p, Σ l : L p, {u : U // P p l u} :=
    ⟨fun x => ⟨x.val.1, x.val.2.1, x.val.2.2, x.property⟩,
     fun ⟨p, l, u⟩ => ⟨⟨p, l, u.1⟩, u.2⟩, fun _ => rfl, fun _ => rfl⟩
  change (_ / (Nat.card (LabelledConfiguration R ε) : ℝ)) ≤ δ
  apply (div_le_iff₀ hC).mpr
  rw [Nat.card_congr e, Nat.card_sigma]
  change _ ≤ δ * (Nat.card (Σ p, L p × U) : ℝ)
  rw [Nat.card_sigma, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  rw [Nat.card_sigma, Nat.cast_sum, Nat.card_prod, Nat.cast_mul]
  calc
    _ ≤ ∑ l : L p, δ * Nat.card U := Finset.sum_le_sum fun l _ => (div_le_iff₀ hU).mp (hP p l)
    _ = _ := by simp [← Nat.card_eq_fintype_card]; ring

end Erdos1162
