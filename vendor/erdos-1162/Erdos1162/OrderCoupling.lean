module

public import Erdos1162.ConfigurationEmbedding
public import Erdos1162.ConfigurationLaw
public import Erdos1162.CountingFormula
import Erdos1162.CountTransfer
import Mathlib.Data.SetLike.Fintype

/-!
# Coupling bounds between configurations and subgroups

`uniformFraction_coupling_bound` and `uniformFraction_coupling_error` bound the difference of event
probabilities under two uniform samples that agree on an embedded set of valid records, by the
unmatched fraction, or by the invalid fraction plus the relative excess of the target count.
`subgroup_order_event_coupling_bound` applies this in each degree `n` to compare any order event for
configurations with the same event for subgroups of `S_n`.
-/

public section

namespace Erdos1162

private theorem matched_fraction_le {X Y : Type*} [Finite X] [Finite Y] [Nonempty Y]
    (f : X ↪ Y) (U : X → Prop) (V : Y → Prop) (hf : ∀ x, U x → V (f x))
    {D : ℝ} (hY : (Nat.card Y : ℝ) ≤ D) :
    (Nat.card {x // U x} : ℝ) / D ≤ uniformFraction V := by
  let g : {x // U x} → {y // V y} := fun x => ⟨f x.val, hf _ x.property⟩
  have hg : Function.Injective g := fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h))
  have hpos : (0 : ℝ) < Nat.card Y := by exact_mod_cast Nat.card_pos
  apply (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hY).trans
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.card_le_card_of_injective g hg) hpos.le

/-- For two uniform samples that agree on an embedded set of valid records,
the unmatched fraction bounds the difference for every event. -/
theorem uniformFraction_coupling_bound {C A : Type*} [Finite C] [Finite A]
    [Nonempty C] [Nonempty A] (valid : C → Prop) (e : {x // valid x} ↪ A)
    (P : C → Prop) (Q : A → Prop) (he : ∀ x, P x.val ↔ Q (e x)) :
    |uniformFraction P - uniformFraction Q| ≤
      1 - (Nat.card {x // valid x} : ℝ) / max (Nat.card C : ℝ) (Nat.card A : ℝ) := by
  classical
  let D := max (Nat.card C : ℝ) (Nat.card A : ℝ)
  let G := {x // valid x}
  let U (x : G) := P x.val
  let incl : G ↪ C := ⟨Subtype.val, Subtype.val_injective⟩
  have hC : (Nat.card C : ℝ) ≤ D := le_max_left _ _
  have hA : (Nat.card A : ℝ) ≤ D := le_max_right _ _
  have h₁ := matched_fraction_le incl U P (fun _ h => h) hC
  have h₂ := matched_fraction_le e U Q (fun x => (he x).mp) hA
  have h₃ := matched_fraction_le incl (fun x => ¬U x) (fun x => ¬P x) (fun _ h => h) hC
  have h₄ := matched_fraction_le e (fun x => ¬U x) (fun y => ¬Q y)
    (fun x => (he x).not.mp) hA
  have partition : (Nat.card {x // U x} : ℝ) / D + Nat.card {x // ¬U x} / D = Nat.card G / D := by
    rw [← add_div, ← Nat.cast_add, ← Nat.card_sum, Nat.card_congr (Equiv.sumCompl U)]
  rw [uniformFraction_complement] at h₃ h₄
  change |_ - _| ≤ 1 - (Nat.card G : ℝ) / D
  exact abs_le.mpr ⟨by linarith only [h₁, h₄, partition], by linarith only [h₂, h₃, partition]⟩

/-- The error is at most the failed-projection probability plus the relative excess
of the target count over the model count. -/
theorem uniformFraction_coupling_error {C A : Type*} [Finite C] [Finite A]
    [Nonempty C] [Nonempty A] (valid : C → Prop) (e : {x // valid x} ↪ A)
    (P : C → Prop) (Q : A → Prop) (he : ∀ x, P x.val ↔ Q (e x)) :
    |uniformFraction P - uniformFraction Q| ≤ uniformFraction (fun x => ¬valid x) +
      max 0 ((Nat.card A : ℝ) / Nat.card C - 1) := by
  apply (uniformFraction_coupling_bound valid e P Q he).trans
  rw [uniformFraction_complement]
  let c := (Nat.card C : ℝ)
  let a := (Nat.card A : ℝ)
  let v := (Nat.card {x // valid x} : ℝ)
  have hc : 0 < c := by dsimp [c]; exact_mod_cast Nat.card_pos
  have ha : 0 < a := by dsimp [a]; exact_mod_cast Nat.card_pos
  have hv : v ≤ a := by dsimp [v,a]; exact_mod_cast Nat.card_le_card_of_injective e e.injective
  change 1 - v / max c a ≤ 1 - v / c + max 0 (a / c - 1)
  rcases le_total a c with h | h
  · rw [max_eq_left h, max_eq_left (sub_nonpos.mpr ((div_le_one hc).mpr h)), add_zero]
  · rw [max_eq_right h, max_eq_right (sub_nonneg.mpr ((one_le_div hc).mpr h))]
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hv)]

/-- Uniform finite-degree error for any order event, including single order values. -/
theorem subgroup_order_event_coupling_bound (n : ℕ) (event : ℕ → Prop) :
    |uniformFraction (fun x : DegreeConfiguration n => event (configurationOrder x)) -
      fraction n (fun H => event (Nat.card H))| ≤
      1 - (Nat.card {x : DegreeConfiguration n // ConfigurationFull x} : ℝ) /
        max (subgroupCountBenchmark n) (Nat.card (Subgroup (Equiv.Perm (Fin n))) : ℝ) := by
  rw [← card_configuration_eq_benchmark]
  apply uniformFraction_coupling_bound ConfigurationFull (configurationEmbedding n)
  intro x
  rw [card_configurationEmbedding]
  rfl

end Erdos1162
