module

public import Erdos1162.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Comparison of uniform event fractions

Defines `uniformFraction P`, the proportion of a finite space satisfying `P`.
`uniformFraction_restriction_bound` and `uniformFraction_equiv_bound` bound the change of an event
probability under restriction to valid objects, or under a bijection of valid parts preserving the
event, by the discarded proportions. Given a bijection between valid configurations and canonical
subgroups that matches the model order with the subgroup order,
`subgroup_order_limit_of_configuration_equiv` transfers limits of order events from configurations
to actual subgroups when both discarded shares vanish.
-/

@[expose] public section

open Filter

namespace Erdos1162

/-- The proportion of a finite space satisfying an event. -/
noncomputable def uniformFraction {α : Type*} (P : α → Prop) : ℝ :=
  (Nat.card {x // P x} : ℝ) / Nat.card α

private theorem uniformFraction_mem_Icc {α : Type*} [Finite α] (P : α → Prop) :
    uniformFraction P ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by unfold uniformFraction; positivity, ?_⟩
  unfold uniformFraction
  exact div_le_one_of_le₀ (by exact_mod_cast Finite.card_subtype_le P) (by positivity)

private theorem card_split {α : Type*} [Finite α] (G : α → Prop) :
    Nat.card {x // G x} + Nat.card {x // ¬ G x} = Nat.card α := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl G)

private theorem event_card_split {α : Type*} [Finite α] (P G : α → Prop) :
    Nat.card {x : {x // G x} // P x.1} + Nat.card {x : {x // ¬ G x} // P x.1} =
      Nat.card {x // P x} := by
  let swap (Q : α → Prop) :
      {x : {x // Q x} // P x.1} ≃ {x : {x // P x} // Q x.1} :=
    ⟨fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩, fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr (swap G), Nat.card_congr (swap (fun x => ¬ G x))]
  exact card_split (fun x : {x // P x} => G x.1)

private theorem uniformFraction_mul_card {α : Type*} [Finite α] (P : α → Prop) :
    uniformFraction P * Nat.card α = Nat.card {x // P x} := by
  unfold uniformFraction
  rcases eq_or_ne (Nat.card α) 0 with h | h
  · have hz : Nat.card {x // P x} = 0 :=
      Nat.eq_zero_of_le_zero (h ▸ Finite.card_subtype_le P)
    simp [h, hz]
  · exact div_mul_cancel₀ _ (by exact_mod_cast h)

/-- Restriction to the valid objects changes any event probability by at most the
discarded proportion. This includes the case of an empty valid set. -/
theorem uniformFraction_restriction_bound {α : Type*} [Finite α] [Nonempty α]
    (P G : α → Prop) :
    |uniformFraction P - uniformFraction (fun x : {x // G x} => P x.1)| ≤
      uniformFraction (fun x => ¬ G x) := by
  let pg := uniformFraction (fun x : {x // G x} => P x.1)
  let pb := uniformFraction (fun x : {x // ¬ G x} => P x.1)
  have htotal : (0 : ℝ) < Nat.card α := by exact_mod_cast Nat.card_pos
  have hsplit : (Nat.card {x // G x} : ℝ) + Nat.card {x // ¬ G x} = Nat.card α := by
    exact_mod_cast card_split G
  have hmass : pg * Nat.card {x // G x} + pb * Nat.card {x // ¬ G x} =
      uniformFraction P * Nat.card α := by
    dsimp only [pg, pb]
    rw [uniformFraction_mul_card, uniformFraction_mul_card, uniformFraction_mul_card]
    exact_mod_cast event_card_split P G
  have hp : |pb - pg| ≤ 1 := by
    have hg := uniformFraction_mem_Icc (fun x : {x // G x} => P x.1)
    have hb := uniformFraction_mem_Icc (fun x : {x // ¬ G x} => P x.1)
    exact abs_le.mpr ⟨by dsimp [pb, pg]; linarith [hg.1, hb.2, hg.2, hb.1],
      by dsimp [pb, pg]; linarith [hg.1, hb.2]⟩
  change |uniformFraction P - pg| ≤ (Nat.card {x // ¬ G x} : ℝ) / Nat.card α
  apply (le_div_iff₀ htotal).2
  rw [← abs_of_pos htotal, ← abs_mul]
  have hid : (uniformFraction P - pg) * Nat.card α =
      (pb - pg) * Nat.card {x // ¬ G x} := by
    rw [sub_mul, ← hmass, ← hsplit, mul_add]
    ring
  rw [hid, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Nat.card {x // ¬ G x})]
  simpa using mul_le_mul_of_nonneg_right hp (by positivity : (0 : ℝ) ≤ Nat.card {x // ¬ G x})

/-- A bijection of the valid parts that preserves the event bounds the difference
of the two uniform probabilities by the sum of the discarded proportions. -/
theorem uniformFraction_equiv_bound {α β : Type*} [Finite α] [Finite β] [Nonempty α] [Nonempty β]
    (P G : α → Prop) (Q V : β → Prop) (e : {x // G x} ≃ {y // V y})
    (he : ∀ x, P x.1 ↔ Q (e x).1) :
    |uniformFraction P - uniformFraction Q| ≤
      uniformFraction (fun x => ¬ G x) + uniformFraction (fun y => ¬ V y) := by
  have heq : uniformFraction (fun x : {x // G x} => P x.1) =
      uniformFraction (fun y : {y // V y} => Q y.1) := by
    unfold uniformFraction
    rw [Nat.card_congr e, Nat.card_congr (e.subtypeEquiv (q := fun y => Q y.1) he)]
  calc
    _ ≤ |uniformFraction P - uniformFraction (fun x : {x // G x} => P x.1)| +
        |uniformFraction (fun x : {x // G x} => P x.1) - uniformFraction Q| :=
      abs_sub_le _ _ _
    _ ≤ _ := by
      refine add_le_add (uniformFraction_restriction_bound P G) ?_
      rw [heq, abs_sub_comm]
      exact uniformFraction_restriction_bound Q V

/-- An order-preserving correspondence transfers limits of order events from
labelled configurations to actual subgroups when both discarded shares vanish. -/
theorem subgroup_order_limit_of_configuration_equiv
    {C : ℕ → Type*} [∀ n, Finite (C n)] [∀ n, Nonempty (C n)]
    (valid : (n : ℕ) → C n → Prop)
    (canonical : (n : ℕ) → Subgroup (Equiv.Perm (Fin n)) → Prop)
    (realize : ∀ n, {x // valid n x} ≃ {H // canonical n H})
    (modelOrder : (n : ℕ) → C n → ℕ)
    (horder : ∀ n (x : {x // valid n x}), modelOrder n x.1 = Nat.card (realize n x).1)
    (hinvalid : Tendsto (fun n => uniformFraction (fun x => ¬ valid n x)) atTop (nhds 0))
    (hmissing : Tendsto (fun n => fraction n (fun H => ¬ canonical n H)) atTop (nhds 0))
    (event : ℕ → ℕ → Prop) {L : ℝ}
    (hmodel : Tendsto (fun n => uniformFraction (fun x => event n (modelOrder n x)))
      atTop (nhds L)) :
    Tendsto (fun n => fraction n (fun H => event n (Nat.card H))) atTop (nhds L) := by
  let a (n : ℕ) := fraction n (fun H => event n (Nat.card H))
  let b (n : ℕ) := uniformFraction (fun x => event n (modelOrder n x))
  have hbound (n : ℕ) : |a n - b n| ≤
      uniformFraction (fun x => ¬ valid n x) + fraction n (fun H => ¬ canonical n H) := by
    let _ : Finite (Subgroup (Equiv.Perm (Fin n))) :=
      Finite.of_injective (fun H : Subgroup (Equiv.Perm (Fin n)) => (H : Set (Equiv.Perm (Fin n))))
        SetLike.coe_injective
    rw [abs_sub_comm]
    exact uniformFraction_equiv_bound _ _ _ _ (realize n) (fun x => by rw [horder n x])
  have hsub : Tendsto (fun n => a n - b n) atTop (nhds 0) := by
    apply squeeze_zero_norm hbound
    simpa using hinvalid.add hmissing
  change Tendsto a atTop (nhds L)
  change Tendsto b atTop (nhds L) at hmodel
  simpa only [sub_add_cancel, zero_add] using hsub.add hmodel

end Erdos1162
