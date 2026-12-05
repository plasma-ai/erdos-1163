module

public import Erdos1162.OrbitFibreMoment
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Quadratic deficit for large orbit fibres

Defines `largeOrbitFibreCount b v L t`, the total number of orbit quotient maps to `L` over the
exteriors `J ≤ S_b` having at least `t` such maps. Assuming the coarse upper bound of Roney-Dougal
and Tracey, `|Sub(S_n)| ≤ 2^{(1/16+δ)n²}` eventually for every `δ > 0`,
`largeOrbitFibreCount_quadratic_deficit` shows that for `v > 0` and `e > 0` the count at threshold
`⌈2^{(v/8 + e)b}⌉` is eventually at most `2^{(1/16 - 2e²/v²)b²}`.
-/

@[expose] public section

open Equiv Filter
open scoped Topology

namespace Erdos1162

/-- Number of quotient maps over exteriors having at least the given number of maps. -/
noncomputable def largeOrbitFibreCount (b v : ℕ) (L : Subgroup (Perm (Fin v))) (t : ℕ) : ℕ :=
  ∑ J : Subgroup (Perm (Fin b)), if t ≤ Nat.card (OrbitQuotientMap J L) then
    Nat.card (OrbitQuotientMap J L) else 0

/-- For a fixed local action, exteriors with more than the typical exponential
number of maps have a quadratic deficit in their total contribution. The count
input is the coarse upper bound of Roney-Dougal and Tracey. -/
theorem largeOrbitFibreCount_quadratic_deficit
    (coarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))) : ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2))
    {v : ℕ} (hv : 0 < v) (L : Subgroup (Perm (Fin v))) {e : ℝ} (he : 0 < e) :
    ∀ᶠ b : ℕ in atTop,
      (largeOrbitFibreCount b v L ⌈(2:ℝ)^(((v:ℝ)/8+e)*b)⌉₊ : ℝ) ≤
        (2:ℝ)^((1/16-2*e^2/(v:ℝ)^2)*(b:ℝ)^2) := by
  let k := 8*e/(v:ℝ)^2
  let q (b : ℕ) := ⌊k*(b:ℝ)⌋₊
  let m (b : ℕ) := b+(q b+1)*v
  let d := (e^2/(v:ℝ)^2)/(1+k*v)^2
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have hk : 0 < k := by dsimp [k]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hq : Tendsto (fun b : ℕ => (q b : ℝ)/b) atTop (𝓝 k) :=
    (tendsto_nat_floor_mul_div_atTop hk.le).comp tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun b : ℕ => (1:ℝ)/b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun b : ℕ => (m b : ℝ)/b) atTop (𝓝 (1+k*v)) := by
    have h := ((hq.add hi).mul_const (v:ℝ)).const_add 1
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with b hb
    dsimp [m]
    push_cast
    field_simp
  have hlim := ((hm.pow 2).const_mul (1/16+d)).sub (hq.const_mul ((v:ℝ)/8+e))
  have hgap : (1/16+d)*(1+k*v)^2-((v:ℝ)/8+e)*k < 1/16-2*e^2/(v:ℝ)^2 := by
    have hkd : 0 < 1+k*v := by positivity
    have hde : d*(1+k*v)^2 = e^2/(v:ℝ)^2 := div_mul_cancel₀ _ (pow_ne_zero _ hkd.ne')
    rw [add_mul, hde]
    dsimp [k]
    field_simp
    nlinarith only [sq_pos_of_pos he, hv']
  have hm' : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun b => Nat.le_add_right b _) tendsto_id
  filter_upwards [hlim.eventually_lt_const hgap, hm'.eventually (coarse d hd),
    eventually_ge_atTop 1] with b hex hc hb
  let x := ((v:ℝ)/8+e)*b
  let t := ⌈(2:ℝ)^x⌉₊
  have hp : 0 < (2:ℝ)^(x*(q b)) := by positivity
  have hmoment := orbitQuotientMap_tail_le b v (q b) t L
  have hcast : (t:ℝ)^(q b) * largeOrbitFibreCount b v L t ≤
      (Nat.card (Subgroup (Perm (Fin (m b)))) : ℝ) := by exact_mod_cast hmoment
  have hreal : (2:ℝ)^(x*(q b)) * largeOrbitFibreCount b v L t ≤
      (2:ℝ)^((1/16+d)*(m b:ℝ)^2) := by
    apply le_trans _ (hcast.trans hc)
    rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
    gcongr
    exact Nat.le_ceil _
  change (largeOrbitFibreCount b v L t : ℝ) ≤ _
  apply le_trans (b := (2:ℝ)^((1/16+d)*(m b:ℝ)^2) / (2:ℝ)^(x*(q b)))
  · exact (le_div_iff₀ hp).mpr (by simpa only [mul_comm (largeOrbitFibreCount b v L t : ℝ)] using hreal)
  rw [← Real.rpow_sub (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  change (1/16+d)*((m b:ℝ)/b)^2 - ((v:ℝ)/8+e)*((q b:ℝ)/b) < _ at hex
  have hbp : (0:ℝ) < b := by exact_mod_cast hb
  have h := mul_lt_mul_of_pos_right hex (sq_pos_of_pos hbp)
  dsimp [x]
  field_simp at h ⊢
  nlinarith only [h]

end Erdos1162
