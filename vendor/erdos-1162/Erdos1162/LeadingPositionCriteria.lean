module

public import Erdos1162.LeadingCoordinates
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Fin.Basic

/-! Criteria for leading positions.

The image of a vector under a linear map of coordinate spaces has a prescribed
leading position when the columns of the map up to the leading position of the
vector vanish beyond it, and the column at the leading position is the only one
reaching it. The stacked vector `(z | s)`, with `z` in the lower block and `s` in
the upper block, has its leading position in the upper block exactly when `s` is
nonzero, at the leading position of `s`; and in the lower block exactly when
`s = 0`, at the leading position of `z`. -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

variable {ι κ k : Type*}

section Column

variable [Fintype ι] [DecidableEq ι] [Field k]

/-- The column expansion of a linear map: `(A v)_c = ∑ j, v_j A(1_j)_c`. -/
private theorem linearMap_apply_eq_sum (A : (ι → k) →ₗ[k] κ → k) (v : ι → k) (c : κ) :
    A v c = ∑ j, v j * A (Pi.single j 1) c := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp [Finset.sum_apply]

variable [LinearOrder ι] [LinearOrder κ]

/-- The column criterion: if `v` has leading position `a`, the column `A(1_a)` is nonzero
at `b`, the columns `A(1_j)` with `j < a` vanish at `b`, and the columns `A(1_j)` with
`j ≤ a` vanish beyond `b`, then `A v` has leading position `b`. -/
theorem IsLeadingPosition.map_of_column {A : (ι → k) →ₗ[k] κ → k} {v : ι → k} {a : ι} {b : κ}
    (hv : IsLeadingPosition v a) (hab : A (Pi.single a 1) b ≠ 0)
    (hlt : ∀ j < a, A (Pi.single j 1) b = 0)
    (hle : ∀ j ≤ a, ∀ c, b < c → A (Pi.single j 1) c = 0) :
    IsLeadingPosition (A v) b := by
  refine ⟨?_, fun c hc => ?_⟩
  · rw [linearMap_apply_eq_sum, Fintype.sum_eq_single a]
    · exact mul_ne_zero hv.apply_ne_zero hab
    · intro j hja
      rcases lt_or_gt_of_ne hja with h | h
      · rw [hlt j h, mul_zero]
      · rw [hv.apply_eq_zero_of_lt h, zero_mul]
  · rw [linearMap_apply_eq_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases le_or_gt j a with h | h
    · rw [hle j h c hc, mul_zero]
    · rw [hv.apply_eq_zero_of_lt h, zero_mul]

end Column

section Stacked

variable [Zero k] {m n : ℕ} {z : Fin m → k} {s : Fin n → k}

/-- Every position of the lower block lies below every position of the upper block. -/
private theorem castAdd_lt_natAdd (x : Fin m) (y : Fin n) : Fin.castAdd n x < Fin.natAdd m y := by
  rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
  omega

/-- Restriction along a strictly monotone map `e` whose image contains every position above
`e a` keeps the leading position: `v ∘ e` has leading position `a` iff `v` has leading
position `e a`. -/
private theorem isLeadingPosition_comp_iff [LinearOrder ι] [LinearOrder κ] {v : κ → k}
    {e : ι → κ} (he : StrictMono e) {a : ι} (hup : ∀ p, e a < p → ∃ c, e c = p) :
    IsLeadingPosition (v ∘ e) a ↔ IsLeadingPosition v (e a) := by
  constructor
  · intro h
    refine ⟨h.apply_ne_zero, fun p hp => ?_⟩
    obtain ⟨c, rfl⟩ := hup p hp
    exact h.apply_eq_zero_of_lt (he.lt_iff_lt.mp hp)
  · intro h
    exact ⟨h.apply_ne_zero, fun c hc => h.apply_eq_zero_of_lt (he hc)⟩

/-- The stacked vector `(z | s)` has leading position `m + a` in the upper block iff `s` has
leading position `a`: the upper block contains every position above `m + a`, and the stacked
vector restricts to `s` on it. -/
theorem isLeadingPosition_append_natAdd_iff {a : Fin n} :
    IsLeadingPosition (Fin.append z s) (Fin.natAdd m a) ↔ IsLeadingPosition s a := by
  have hup (p : Fin (m + n)) (hp : Fin.natAdd m a < p) : ∃ c, Fin.natAdd m c = p := by
    rw [Fin.lt_def, Fin.val_natAdd] at hp
    have hpm := p.isLt
    exact ⟨⟨p.val - m, by omega⟩, Fin.ext (by rw [Fin.val_natAdd, Fin.val_mk]; omega)⟩
  rw [← isLeadingPosition_comp_iff (Fin.strictMono_natAdd m) hup,
    show Fin.append z s ∘ Fin.natAdd m = s from funext (Fin.append_right z s)]

/-- The stacked vector `(z | s)` has leading position `a` in the lower block iff `z` has
leading position `a` and `s = 0`. -/
theorem isLeadingPosition_append_castAdd_iff {a : Fin m} :
    IsLeadingPosition (Fin.append z s) (Fin.castAdd n a) ↔ IsLeadingPosition z a ∧ s = 0 := by
  rw [isLeadingPosition_iff, isLeadingPosition_iff, Fin.append_left]
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨⟨ha, fun c hc => ?_⟩, funext fun c => ?_⟩
    · rw [← Fin.append_left z s c]
      exact h _ ((Fin.strictMono_castAdd n).lt_iff_lt.mpr hc)
    · rw [Pi.zero_apply, ← Fin.append_right z s c]
      exact h _ (castAdd_lt_natAdd a c)
  · rintro ⟨⟨ha, h⟩, rfl⟩
    refine ⟨ha, fun c hc => ?_⟩
    induction c using Fin.addCases with
    | left x =>
      rw [Fin.append_left]
      exact h x ((Fin.strictMono_castAdd n).lt_iff_lt.mp hc)
    | right y => rw [Fin.append_right, Pi.zero_apply]

end Stacked

end Erdos1162
