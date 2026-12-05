module

public import Erdos1162.LocalProfileMass
public import Erdos1162.PoissonLocalLimit
import Erdos1162.PoissonResidues
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Local limit for the averaged order residue mass

The standard normal density `φ` is bounded by one and is 1-Lipschitz. For `r → ∞` and markers
eventually satisfying `s ≤ 1`, `orderResidueMass_local_limit` averages `orderResidueMass` over the
binary subspace dimension at rank `⌊n/2⌋`. After scaling by `r/√6`, the difference from
`φ((h - center n r)/(r/√24))/2` tends to zero uniformly over integer exponents `h`, with the factor
`1/2` coming from the parity constraint on the cyclic count already averaged in `orderResidueMass`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace Erdos1162

private theorem gaussian_constant_le_one : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
  apply inv_le_one_of_one_le₀
  exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [Real.pi_gt_three])

theorem normal_density_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  exact mul_le_one₀ gaussian_constant_le_one (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))

private theorem normal_density_shift (x y : ℝ) :
    |gaussianPDFReal 0 1 x - gaussianPDFReal 0 1 y| ≤ |x-y| := by
  let c := (Real.sqrt (2 * Real.pi))⁻¹
  let f (u : ℝ) := c * Real.exp (-(u^2)/2)
  have hf (u : ℝ) : HasDerivAt f (c * (Real.exp (-(u^2)/2) * (-u))) u := by
    have hp : HasDerivAt (fun z : ℝ => -(z^2)/2) (-u) u := by
      convert (((hasDerivAt_id u).pow 2).neg.div_const 2) using 1
      all_goals first | rfl | (simp; ring)
    exact hp.exp.const_mul c
  have hb (u : ℝ) : ‖c * (Real.exp (-(u^2)/2) * (-u))‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (by dsimp [c]; positivity : 0 ≤ c), neg_div, Real.exp_neg]
    rw [show (Real.exp (u ^ 2 / 2))⁻¹ * |u| = |u| / Real.exp (u^2/2) by ring]
    apply mul_le_one₀ gaussian_constant_le_one (by positivity)
    apply (div_le_one (Real.exp_pos _)).2
    have hu := Real.add_one_le_exp (u^2/2)
    rcases abs_cases u with ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he] <;> nlinarith [sq_nonneg (u-1), sq_nonneg (u+1)]
  have he := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hf z).hasDerivWithinAt) (fun z _ => hb z) (Set.mem_univ y) (Set.mem_univ x)
  simpa [f, c, gaussianPDFReal] using he

private theorem poisson_parity_tendsto (r : ℕ → ℝ≥0) (hr : Tendsto (fun n => (r n : ℝ)) atTop atTop)
    (R s : ℕ → ℕ) :
    Tendsto (fun n => (poissonMeasure (r n / 2)).real {a : ℕ | (a+s n)%2 = R n%2})
      atTop (𝓝 (1/2)) := by
  let i (n : ℕ) : Fin 4 := ⟨(R n + s n)%2, by omega⟩
  let j (n : ℕ) : Fin 4 := ⟨(R n + s n)%2 + 2, by omega⟩
  have hrate : Tendsto (fun n => ((r n / 2 : ℝ≥0) : ℝ)) atTop atTop := by
    simpa using hr.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have ht := (poisson_residue_four_tendsto hrate i).add (poisson_residue_four_tendsto hrate j)
  norm_num at ht
  apply ht.congr
  intro n
  have he : {a : ℕ | (a+s n)%2 = R n%2} =
      {a | a%4 = (i n).val} ∪ {a | a%4 = (j n).val} := by
    ext a
    change (a+s n)%2 = R n%2 ↔ a%4 = (R n+s n)%2 ∨ a%4 = (R n+s n)%2 + 2
    omega
  rw [he, measureReal_union]
  · rw [Set.disjoint_left]
    intro a hi hj
    change a%4 = (R n+s n)%2 at hi
    change a%4 = (R n+s n)%2 + 2 at hj
    omega
  · exact .of_discrete

/-- Bound a difference of means using a uniform estimate off an exceptional set. -/
private theorem average_error_le {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (S : Set X) (hS : MeasurableSet S)
    {a b : ℝ} (ha : 0 ≤ a) (hout : ∀ x ∉ S, |f x - g x| ≤ a)
    (hall : ∀ x, |f x - g x| ≤ b) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ a + b * μ.real S := by
  let B := S.indicator (fun _ : X => b)
  have hB : Integrable B μ := (integrable_const _).indicator hS
  rw [← integral_sub hf hg, ← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le ((integrable_const a).add hB)
    (f := fun x => f x - g x) (ae_of_all _ fun x => by
      by_cases hx : x ∈ S
      · change |f x-g x| ≤ a + B x
        simpa [B, hx] using (hall x).trans (le_add_of_nonneg_left ha)
      · simpa [B, hx, Real.norm_eq_abs] using hout x hx)
  simpa [B, integral_add (integrable_const a) hB, integral_indicator_const _ hS, mul_comm] using h

private theorem order_argument_error (n s a k : ℕ) (h : ℤ) {r w : ℝ} (hr : 0 < r)
    (hs : s ≤ 1) (hw : 1 ≤ w) (ha : |(a : ℝ)-r/2| ≤ w)
    (hk : |(k : ℝ)-((n/2 : ℕ) : ℝ)/2| ≤ w) (hp : (a+s)%2 = (n/2)%2) :
    |((((orderDifferenceNumerator (n/2) s k a h / 2 : ℤ) : ℝ) - r^2/12) / (r/Real.sqrt 6)) -
      (((h : ℝ) - center n r) / (r/Real.sqrt 24))| ≤ 3*w / (r/Real.sqrt 6) := by
  have hj : 2 * (orderDifferenceNumerator (n/2) s k a h / 2) = orderDifferenceNumerator (n/2) s k a h := by
    unfold orderDifferenceNumerator
    omega
  have hj' := congrArg (fun x : ℤ => (x : ℝ)) hj
  simp only [Int.cast_mul, Int.cast_ofNat, orderDifferenceNumerator, Int.cast_add, Int.cast_sub, Int.cast_natCast] at hj'
  have he : Real.sqrt 24 = 2 * Real.sqrt 6 := by
    rw [show (24 : ℝ) = 4 * 6 by norm_num, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    norm_num [show Real.sqrt 4 = 2 by exact_mod_cast Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  have hd : 0 < r / Real.sqrt 6 := by positivity
  rw [show ((h:ℝ)-center n r)/(r/Real.sqrt 24) = (2*((h:ℝ)-center n r))/(r/Real.sqrt 6) by rw [he]; ring, center, ← sub_div,
    abs_div, abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  have hs' : (s : ℝ) ≤ 1 := by exact_mod_cast hs
  rw [abs_le] at ha hk ⊢
  change 2 * (((orderDifferenceNumerator (n/2) s k a h / 2 : ℤ) : ℝ)) = _ at hj'
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) s]

private theorem integrable_of_discrete_bound {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} {b : ℝ} (h : ∀ x, |f x| ≤ b) : Integrable f μ :=
  (integrable_const b).mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ h)

/-- Averaging the lattice atom over the cyclic count and the binary subspace
dimension contributes one half of the standard Gaussian density, uniformly
in the exponent. The half comes from the parity required of the cyclic count. -/
theorem orderResidueMass_local_limit {r : ℕ → ℝ≥0} (hr : Tendsto (fun n => (r n : ℝ)) atTop atTop)
    (s : ℕ → ℕ) (hs : ∀ᶠ n in atTop, s n ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ h : ℤ,
      |((r n : ℝ) / Real.sqrt 6) * (∫ k, orderResidueMass (r n) (n/2) (s n) k h ∂subspaceRankLaw (n/2)) -
        gaussianPDFReal 0 1 (((h : ℝ) - center n (r n)) / ((r n : ℝ)/Real.sqrt 24)) / 2| < ε := by
  intro ε hε
  let c := min (ε/100) (1/10)
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  have hcε : 100*c ≤ ε := by linarith [min_le_left (ε/100) (1/10:ℝ)]
  have hc1 : c ≤ 1/10 := min_le_right ..
  let w (n : ℕ) := c * (r n : ℝ)
  have hw : Tendsto w atTop atTop := hr.const_mul_atTop hc
  have hK := subspaceDimensionTail_tendsto (fun n => n/2) w hw
  have hA := hr.const_div_atTop (1/(2*c^2))
  have hP := poisson_parity_tendsto r hr (fun n => n/2) s
  filter_upwards [hs, hr.eventually_gt_atTop 0, hw.eventually_ge_atTop 1,
    hK.eventually_lt_const hc, hA.eventually_lt_const hc, Metric.tendsto_nhds.mp hP c hc,
    poisson_difference_local_limit r hr c hc] with n hsn hrn hwn hkTail haTail hpTail hlocal
  intro h
  let R := n/2
  let d := (r n : ℝ)/Real.sqrt 6
  let μ := (poissonMeasure (r n/2)).prod (subspaceRankLaw R)
  let g := gaussianPDFReal 0 1 (((h : ℝ) - center n (r n)) / ((r n : ℝ)/Real.sqrt 24))
  let P := {a : ℕ | (a+s n)%2 = R%2}
  let atom (x : ℕ × ℕ) := (pairMeasure (r n)).real {p | (p.1 : ℤ) - p.2 = orderDifferenceNumerator R (s n) x.2 x.1 h / 2}
  let F (x : ℕ × ℕ) := if x.1 ∈ P then d * atom x else 0
  let G (x : ℕ × ℕ) := if x.1 ∈ P then g else 0
  let A := {a : ℕ | w n < |(a : ℝ)-(r n : ℝ)/2|}
  let K := {k : ℕ | w n ≤ |(k : ℝ)-(R : ℝ)/2|}
  let bad := (A ×ˢ (Set.univ : Set ℕ)) ∪ ((Set.univ : Set ℕ) ×ˢ K)
  have hd : 0 < d := by dsimp [d]; positivity
  have hg₀ : 0 ≤ g := gaussianPDFReal_nonneg ..
  have hg₁ : g ≤ 1 := normal_density_le_one _
  have hf₀ (x) : 0 ≤ F x := by dsimp [F]; split <;> positivity
  have hf₁ (x) : F x ≤ 2 := by
    dsimp only [F]
    split
    · have ht := (abs_lt.mp (hlocal (orderDifferenceNumerator R (s n) x.2 x.1 h / 2))).2
      dsimp [d, atom]
      linarith [normal_density_le_one ((((orderDifferenceNumerator R (s n) x.2 x.1 h / 2 : ℤ) : ℝ) -
        (r n : ℝ)^2/12) / ((r n : ℝ)/Real.sqrt 6))]
    · norm_num
  have hg (x) : |G x| ≤ 1 := by dsimp [G]; split <;> simp [abs_of_nonneg hg₀, hg₁]
  have hall (x) : |F x - G x| ≤ 3 := (abs_sub _ _).trans (by rw [abs_of_nonneg (hf₀ x)]; linarith [hf₁ x, hg x])
  have hout (x : ℕ × ℕ) (hx : x ∉ bad) : |F x - G x| ≤ 10*c := by
    dsimp only [F, G]
    split_ifs with hpar
    · have ha : |(x.1 : ℝ)-(r n : ℝ)/2| ≤ w n := le_of_not_gt fun hh => hx (Or.inl ⟨hh, Set.mem_univ _⟩)
      have hk : |(x.2 : ℝ)-(R : ℝ)/2| ≤ w n := le_of_lt (lt_of_not_ge fun hh => hx (Or.inr ⟨Set.mem_univ _, hh⟩))
      have hz := order_argument_error n (s n) x.1 x.2 h hrn hsn hwn ha hk hpar
      have hl := hlocal (orderDifferenceNumerator R (s n) x.2 x.1 h / 2)
      apply (abs_sub_le (d * atom x) _ g).trans
      apply (add_le_add hl.le ((normal_density_shift _ _).trans hz)).trans
      have he : 3 * w n / ((r n : ℝ)/Real.sqrt 6) = 3*c*Real.sqrt 6 := by dsimp [w]; field_simp
      rw [he]
      nlinarith [mul_le_mul_of_nonneg_left (show Real.sqrt 6 ≤ 3 by norm_num [Real.sqrt_le_iff]) hc.le]
    · simp [hc.le]
  have hbad : μ.real bad ≤ 2*c := by
    apply (measureReal_union_le _ _).trans
    simp only [μ, measureReal_prod_prod, probReal_univ, mul_one, one_mul]
    have hAt := light_count_tail_le (r := r n) hrn hc
    have he : {x : (ℕ × ℕ) × ℕ | c * (r n : ℝ) < |(x.2 : ℝ) - (r n : ℝ)/2|} = Set.univ ×ˢ A := by ext; simp [A,w]
    rw [he, lightMeasure, measureReal_prod_prod, probReal_univ, one_mul] at hAt
    change _ + (subspaceRankLaw R).real {k : ℕ | w n ≤ |(k : ℝ)-(R : ℝ)/2|} ≤ _
    rw [subspaceRankLaw_tail]
    linarith only [hAt, haTail, hkTail]
  have hF := integrable_of_discrete_bound μ (fun x => (abs_of_nonneg (hf₀ x)).trans_le (hf₁ x))
  have hG := integrable_of_discrete_bound μ hg
  have herr := average_error_le μ hF hG bad .of_discrete (by positivity : 0 ≤ 10*c) hout hall
  have hFi : ∫ x, F x ∂μ = d * ∫ k, orderResidueMass (r n) R (s n) k h ∂subspaceRankLaw R := by
    rw [integral_prod_symm F hF, ← integral_const_mul]
    congr with k
    rw [orderResidueMass, ← integral_const_mul]
    congr with a
    change (if (a+s n)%2 = R%2 then d * atom (a,k) else 0) = d * (if (a+s n)%2 = R%2 then _ else 0)
    split_ifs <;> simp [atom]
  have hGi : ∫ x, G x ∂μ = g * (poissonMeasure (r n/2)).real P := by
    rw [integral_prod_symm G hG]
    have he (k : ℕ) : ∫ a : ℕ, G (a,k) ∂poissonMeasure (r n/2) =
        (poissonMeasure (r n/2)).real P * g := by
      simpa [G, Set.indicator_apply] using integral_indicator_const (μ := poissonMeasure (r n/2)) g (.of_discrete (s := P))
    simp only [he, integral_const, probReal_univ, one_smul, mul_comm]
  rw [hFi, hGi] at herr
  have hp : |(poissonMeasure (r n/2)).real P - 1/2| < c := hpTail
  have hparErr : |g * (poissonMeasure (r n/2)).real P - g/2| ≤ c := by
    rw [show g * _ - g / 2 = g * ((poissonMeasure (r n/2)).real P - 1/2) by ring, abs_mul, abs_of_nonneg hg₀]
    exact (mul_le_mul_of_nonneg_right hg₁ (abs_nonneg _)).trans (by simpa using hp.le)
  exact (abs_sub_le _ (g * (poissonMeasure (r n/2)).real P) _).trans_lt
    ((add_le_add herr hparErr).trans_lt (by linarith only [hbad, hcε, hc]))

end Erdos1162
