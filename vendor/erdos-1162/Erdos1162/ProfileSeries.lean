module

public import Erdos1162.ProfileWeights
public import Erdos1162.SeriesExponential

/-!
# Exponential generating series of orbit profiles

`orbitSeries j d` is the exponential generating series of one orbit type of rank `j` with normalizer
of size `d`. The coefficient of `x^R` in the product of the four even orbit series and the marker
factor `(1 + x/6)^ε` is the total profile weight of rank `R` (`coeff_profile_series_product`), and
`coeff_profile_series` identifies it with Sarid's coefficient of
`(1 + x/6)^ε exp(x/2 + x²/6 + x⁴/384)`. Without the marker, `coeff_profile_series_unmarked` recovers
the rational sum `criticalCoefficient R` used in the counting benchmark.
-/

@[expose] public section

open PowerSeries Finset

namespace Erdos1162

/-- The exponential generating series for one orbit type of rank `j`
whose normalizer has size `d`. -/
noncomputable def orbitSeries (j d : ℕ) (hj : j ≠ 0) : PowerSeries ℝ :=
  expand j hj (rescale (1 / (d : ℝ)) (exp ℝ))

private noncomputable def truncatedOrbitSeries (j d R : ℕ) : PowerSeries ℝ :=
  ∑ k ∈ range (R + 1), monomial (j * k) (orbitWeight d k)

private theorem coeff_truncatedOrbitSeries {n R : ℕ} (hn : n ≤ R) (j d : ℕ) (hj : j ≠ 0) :
    coeff n (truncatedOrbitSeries j d R) = coeff n (orbitSeries j d hj) := by
  rw [truncatedOrbitSeries, map_sum, orbitSeries, coeff_expand]
  simp only [coeff_monomial]
  by_cases h : j ∣ n
  · obtain ⟨k, rfl⟩ := h
    rw [if_pos (dvd_mul_right j k), Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hj),
      coeff_rescale, coeff_exp]
    have hk : k ≤ R := (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hj)).trans hn
    rw [sum_eq_single_of_mem k (mem_range.mpr (by omega))]
    · simp [orbitWeight, div_eq_mul_inv]
    · intro u _ hne
      rw [if_neg (by intro h; exact hne ((Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hj) h).symm))]
  · rw [if_neg h]
    apply sum_eq_zero
    intro u _
    exact if_neg (fun he => h ⟨u, he⟩)

private def agreeThrough (R : ℕ) (f g : PowerSeries ℝ) : Prop :=
  ∀ n ≤ R, coeff n f = coeff n g

private theorem agreeThrough_mul {R : ℕ} {f f' g g' : PowerSeries ℝ}
    (hf : agreeThrough R f f') (hg : agreeThrough R g g') :
    agreeThrough R (f * g) (f' * g') := by
  intro n hn
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro p hp
  have hp' := mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

private def markers (ε : Bool) : Finset Bool := if ε then {false, true} else {false}

private def profileBox (R : ℕ) (ε : Bool) : Finset OrbitProfile :=
  let box := range (R+1)
  ((((box ×ˢ box) ×ˢ box) ×ˢ box) ×ˢ markers ε)

private theorem profileFiber_eq_filter (R : ℕ) (ε : Bool) :
    profileFiber R ε = (profileBox R ε).filter (fun p => profileRank p = R) := by
  ext ⟨⟨⟨⟨b,v⟩,a⟩,e⟩,s⟩
  cases ε <;> cases s <;>
    simp [profileBox, markers, profileRank, lightDegree] <;> omega

private theorem sum_monomial_product {α β : Type*} (s : Finset α) (t : Finset β)
    (j : α → ℕ) (k : β → ℕ) (f : α → ℝ) (g : β → ℝ) :
    (∑ x ∈ s, monomial (j x) (f x)) * (∑ y ∈ t, monomial (k y) (g y)) =
      ∑ p ∈ s ×ˢ t, monomial (j p.1 + k p.2) (f p.1 * g p.2) := by
  rw [sum_product]
  simp_rw [sum_mul, mul_sum, monomial_mul_monomial]

private theorem markerSeries_eq (ε : Bool) :
    (1 + C (1 / 6 : ℝ) * X)^ε.toNat =
      ∑ s ∈ markers ε, monomial s.toNat ((1 / 6 : ℝ)^s.toNat) := by
  have h : C (1 / 6 : ℝ) * X = monomial 1 (1 / 6 : ℝ) := by
    rw [X_eq, ← monomial_zero_eq_C_apply, monomial_mul_monomial]
    simp
  rw [h]
  cases ε <;> simp [markers]

private theorem truncProduct_eq (R : ℕ) (ε : Bool) :
    truncatedOrbitSeries 2 8 R * truncatedOrbitSeries 2 24 R *
        truncatedOrbitSeries 1 2 R * truncatedOrbitSeries 4 384 R *
        (1 + C (1 / 6 : ℝ) * X)^ε.toNat =
      ∑ p ∈ profileBox R ε, monomial (profileRank p) (profileWeight p) := by
  rw [markerSeries_eq]
  unfold truncatedOrbitSeries
  rw [sum_monomial_product, sum_monomial_product, sum_monomial_product, sum_monomial_product]
  apply sum_congr rfl
  rintro ⟨⟨⟨⟨b,v⟩,a⟩,e⟩,s⟩ _
  dsimp [profileRank, profileWeight, lightDegree]
  congr 2
  omega

/-- The normalized count of all orbit profiles is the indicated coefficient
of the product of their exponential generating series. -/
theorem coeff_profile_series_product (R : ℕ) (ε : Bool) :
    coeff R (orbitSeries 2 8 (by decide) * orbitSeries 2 24 (by decide) *
      orbitSeries 1 2 (by decide) * orbitSeries 4 384 (by decide) *
      (1 + C (1 / 6 : ℝ) * X)^ε.toNat) =
    ∑ p ∈ profileFiber R ε, profileWeight p := by
  have h (j d : ℕ) (hj : j ≠ 0) :
      agreeThrough R (truncatedOrbitSeries j d R) (orbitSeries j d hj) :=
    fun _ hn => coeff_truncatedOrbitSeries hn j d hj
  have hmarker : agreeThrough R ((1 + C (1 / 6 : ℝ) * X)^ε.toNat)
      ((1 + C (1 / 6 : ℝ) * X)^ε.toNat) := fun _ _ => rfl
  rw [← agreeThrough_mul (agreeThrough_mul (agreeThrough_mul
    (agreeThrough_mul (h 2 8 (by decide)) (h 2 24 (by decide))) (h 1 2 (by decide)))
    (h 4 384 (by decide))) hmarker R le_rfl, truncProduct_eq, map_sum, profileFiber_eq_filter,
    sum_filter]
  simp only [coeff_monomial, eq_comm]

/-- Sarid's coefficient is the total labelled profile weight at the prescribed rank. -/
theorem coeff_profile_series (R : ℕ) (ε : Bool) :
    coeff R ((1 + C (1 / 6 : ℝ) * X)^ε.toNat *
      (exp ℝ).subst (C (1 / 2 : ℝ) * X + C (1 / 6 : ℝ) * X^2 +
        C (1 / 384 : ℝ) * X^4)) = ∑ p ∈ profileFiber R ε, profileWeight p := by
  rw [mul_comm, ← profile_exponential_product]
  exact coeff_profile_series_product R ε

/-- The finite rational sum for the unmarked coefficient, with the two rank-two orbit types combined. -/
def criticalCoefficient (R : ℕ) : ℚ :=
  ∑ a ∈ range (R + 1), ∑ c ∈ range (R + 1), ∑ e ∈ range (R + 1),
    if a + 2 * c + 4 * e = R then
      1 / ((2 : ℚ)^a * a.factorial * (6 : ℚ)^c * c.factorial * (384 : ℚ)^e * e.factorial)
    else 0

/-- The unmarked series recovers the rational triple sum used in the counting benchmark. -/
theorem coeff_profile_series_unmarked (R : ℕ) :
    coeff R ((exp ℝ).subst (C (1 / 2 : ℝ) * X + C (1 / 6 : ℝ) * X^2 +
      C (1 / 384 : ℝ) * X^4)) = (criticalCoefficient R : ℝ) := by
  have heq : orbitSeries 1 2 (by decide) * orbitSeries 2 6 (by decide) *
      orbitSeries 4 384 (by decide) =
      (exp ℝ).subst (C (1 / 2 : ℝ) * X + C (1 / 6 : ℝ) * X^2 +
        C (1 / 384 : ℝ) * X^4) := by
    simp (disch := simp) only [orbitSeries, expand_rescale_exp, Nat.cast_ofNat, pow_one,
      exp_subst_add]
  have h (j d : ℕ) (hj : j ≠ 0) :
      agreeThrough R (truncatedOrbitSeries j d R) (orbitSeries j d hj) :=
    fun _ hn => coeff_truncatedOrbitSeries hn j d hj
  rw [← heq, ← agreeThrough_mul (agreeThrough_mul (h 1 2 (by decide)) (h 2 6 (by decide)))
    (h 4 384 (by decide)) R le_rfl]
  unfold truncatedOrbitSeries
  rw [sum_monomial_product, sum_monomial_product, map_sum, criticalCoefficient]
  simp only [sum_product, coeff_monomial, one_mul]
  push_cast
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro e _
  by_cases he : a + 2*c + 4*e = R
  · simp only [he, if_true]
    simp [orbitWeight, div_eq_mul_inv, mul_comm, mul_left_comm]
  · simp [he, ne_comm.mp he]

end Erdos1162
