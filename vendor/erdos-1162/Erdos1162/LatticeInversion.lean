module

public import Erdos1162.PoissonLimit
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fourier inversion for lattice atoms

For an integer-valued random variable `X`, a real center `m` and a scale `d > 0`,
`lattice_atom_inversion` recovers `P(X = k)` for every integer `k`. The integral over `[-πd,πd]` of
the characteristic function of `(X-m)/d` multiplied by `exp(-it(k-m)/d)` equals `2πd·P(X = k)`.
-/

@[expose] public section

open Complex Real MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Erdos1162

private theorem integral_lattice_phase (k : ℤ) (d : ℝ) (hd : 0 < d) :
    (∫ t in -(π * d)..π * d, Complex.exp ((I * k / d) * t)) =
      if k = 0 then ((2 * π * d : ℝ) : ℂ) else 0 := by
  split_ifs with hk
  · subst k
    simp
    ring
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [integral_exp_mul_complex (div_ne_zero (mul_ne_zero I_ne_zero hk') hd')]
  refine div_eq_zero_iff.mpr (.inl (sub_eq_zero.mpr ?_))
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨k, ?_⟩
  push_cast
  field_simp
  norm_num

/-- Fourier inversion at a single integer for a centered and scaled lattice law.
Its fundamental interval has length 2πd, where d is the scaling factor. -/
theorem lattice_atom_inversion {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℤ) (hX : Measurable X)
    (m d : ℝ) (hd : 0 < d) (k : ℤ) :
    let Y (x : Ω) := ((X x : ℝ) - m) / d
    (∫ t in -(π * d)..π * d, charFun (μ.map Y) t *
      Complex.exp (Complex.I * (t : ℂ) * (-((k : ℝ) - m) / d))) =
      ((2 * π * d * μ.real {x | X x = k} : ℝ) : ℂ) := by
  intro Y
  let B := Set.Ioc (-(π * d)) (π * d)
  let phase (t : ℝ) (x : Ω) := Complex.exp ((I * ((X x - k : ℤ) : ℂ) / d) * t)
  have hY : Measurable Y := by dsimp [Y]; fun_prop
  have hphase (t : ℝ) : charFun (μ.map Y) t *
      Complex.exp (I * (t : ℂ) * (-((k : ℝ) - m) / d)) = ∫ x, phase t x ∂μ := by
    rw [charFun_apply_real, integral_map hY.aemeasurable (by fun_prop), ← integral_mul_const]
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    rw [← Complex.exp_add]
    dsimp [phase, Y]
    congr 1
    push_cast
    ring
  have hab : -(π * d) ≤ π * d := by linarith [mul_pos Real.pi_pos hd]
  have hB : IsFiniteMeasure (volume.restrict B) := by dsimp [B]; infer_instance
  have hi : Integrable (Function.uncurry phase) ((volume.restrict B).prod μ) := by
    apply Integrable.of_bound (C := 1)
    · have hz : Measurable (fun p : ℝ × Ω => ((X p.2 - k : ℤ) : ℂ)) :=
        (Measurable.of_discrete (f := fun j : ℤ => (j : ℂ))).comp ((hX.comp measurable_snd).sub measurable_const)
      change AEStronglyMeasurable (fun p : ℝ × Ω => Complex.exp (I * ((X p.2 - k : ℤ) : ℂ) / d * p.1)) _
      exact (Complex.continuous_exp.measurable.comp (((measurable_const.mul hz).div_const _).mul
        (Complex.continuous_ofReal.measurable.comp measurable_fst))).aestronglyMeasurable
    · filter_upwards with p
      change ‖Complex.exp _‖ ≤ 1
      rw [Complex.norm_exp]
      have hreal : I * (((X p.2 - k : ℤ) : ℂ)) / d * p.1 =
          ↑(((X p.2 - k : ℤ) : ℝ) / d * p.1) * I := by push_cast; ring
      rw [hreal]
      simp
  calc
    _ = ∫ t in B, ∫ x, phase t x ∂μ := by simp_rw [hphase]; exact intervalIntegral.integral_of_le hab
    _ = ∫ x, (∫ t in B, phase t x) ∂μ := by exact integral_integral_swap hi
    _ = ∫ x, Set.indicator {x | X x = k} (fun _ => ((2 * π * d : ℝ) : ℂ)) x ∂μ := by
      apply integral_congr_ae (ae_of_all _ fun x => ?_)
      rw [← intervalIntegral.integral_of_le hab]
      dsimp only [phase]
      rw [integral_lattice_phase _ _ hd]
      by_cases hx : X x = k <;> simp [hx, sub_eq_zero]
    _ = _ := by
      have hm : MeasurableSet {x | X x = k} := hX (.of_discrete : MeasurableSet ({k} : Set ℤ))
      rw [integral_indicator hm, setIntegral_const]
      simp [measureReal_def, Complex.real_smul, mul_comm]

end Erdos1162
