module

public import Erdos1162.OrderComparison
import Mathlib.Data.SetLike.Fintype
import Mathlib.Tactic.Linarith

/-!
# Counting through partial embeddings

Treats finite sets `C n` and `A n` with injections of the valid elements of `C n` into `A n`, where
the fraction of invalid elements tends to zero. Then for every `δ > 0`, eventually
`(1 - δ) |C n| ≤ |A n|` (`eventual_card_lower_of_partial_embedding`), and eventually at least
`(L - δ) |C n|` elements of `A n` satisfy the event matching an event of limiting probability `L` on
`C n` (`event_card_lower_of_partial_embedding`). The uniform law on the image inherits limiting
event probabilities (`image_event_limit_of_partial_embedding`).
-/

public section

open Filter

namespace Erdos1162

/-- An injection on an asymptotically full set gives a lower bound on the size of the target. -/
theorem eventual_card_lower_of_partial_embedding {C A : ℕ → Type*}
    [∀ n, Finite (C n)] [∀ n, Nonempty (C n)] [∀ n, Finite (A n)]
    (valid : (n : ℕ) → C n → Prop) (e : ∀ n, {x // valid n x} ↪ A n)
    (hbad : Tendsto (fun n => uniformFraction (fun x => ¬ valid n x)) atTop (nhds 0))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (1 - δ) * Nat.card (C n) ≤ (Nat.card (A n) : ℝ) := by
  classical
  filter_upwards [hbad.eventually_lt_const hδ] with n hn
  have hc : (Nat.card (C n) : ℝ) > 0 := by exact_mod_cast Nat.card_pos
  have hparts : (Nat.card {x // valid n x} : ℝ) + Nat.card {x // ¬ valid n x} = Nat.card (C n) := by
    exact_mod_cast (Nat.card_sum (α := {x // valid n x}) (β := {x // ¬ valid n x})).symm.trans
      (Nat.card_congr (Equiv.sumCompl (valid n)))
  have he : (Nat.card {x // valid n x} : ℝ) ≤ Nat.card (A n) := by
    exact_mod_cast Nat.card_le_card_of_injective (e n) (e n).injective
  have hsmall := (div_lt_iff₀ hc).mp hn
  linarith

/-- Valid configurations inject into the actual event. Counting the failed configurations
separately gives a lower bound for the number of actual objects satisfying the event. -/
theorem event_card_lower_of_partial_embedding {C A : ℕ → Type*}
    [∀ n, Finite (C n)] [∀ n, Nonempty (C n)] [∀ n, Finite (A n)]
    (valid : (n : ℕ) → C n → Prop) (e : ∀ n, {x // valid n x} ↪ A n)
    (P : (n : ℕ) → C n → Prop) (Q : (n : ℕ) → A n → Prop)
    (hPQ : ∀ n (x : {x // valid n x}), P n x.val → Q n (e n x))
    (hbad : Tendsto (fun n => uniformFraction (fun x => ¬ valid n x)) atTop (nhds 0))
    {L : ℝ} (hP : Tendsto (fun n => uniformFraction (P n)) atTop (nhds L))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (L - δ) * Nat.card (C n) ≤ (Nat.card {y // Q n y} : ℝ) := by
  classical
  have hlim := hP.sub hbad
  rw [sub_zero] at hlim
  filter_upwards [hlim.eventually_const_lt (sub_lt_self L hδ)] with n hn
  let f (x : {x // P n x}) : {y // Q n y} ⊕ {x // ¬ valid n x} :=
    if h : valid n x.val then Sum.inl ⟨e n ⟨x.val, h⟩, hPQ n _ x.property⟩
    else Sum.inr ⟨x.val, h⟩
  have hf : Function.Injective f := by
    intro x y h
    dsimp only [f] at h
    split_ifs at h with hx hy hy
    · exact Subtype.ext (congrArg (fun z : {x // valid n x} => z.val) ((e n).injective
        (congrArg Subtype.val (Sum.inl.inj h))))
    · exact Subtype.ext (congrArg (fun z : {x // ¬ valid n x} => z.val) (Sum.inr.inj h))
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sum] at hc
  have hc' : (Nat.card {x // P n x} : ℝ) ≤
      Nat.card {y // Q n y} + Nat.card {x // ¬ valid n x} := by exact_mod_cast hc
  change L - δ < (_ : ℝ) / Nat.card (C n) - _ / Nat.card (C n) at hn
  rw [← sub_div] at hn
  have hpos : (0 : ℝ) < Nat.card (C n) := by exact_mod_cast Nat.card_pos
  linarith [(lt_div_iff₀ hpos).mp hn]

/-- The uniform law on the actual image of valid configurations inherits all
limiting event probabilities when the fraction of invalid configurations vanishes. -/
theorem image_event_limit_of_partial_embedding {C A : ℕ → Type*}
    [∀ n, Finite (C n)] [∀ n, Nonempty (C n)]
    (valid : (n : ℕ) → C n → Prop) (e : ∀ n, {x // valid n x} ↪ A n)
    (P : (n : ℕ) → C n → Prop) (Q : (n : ℕ) → A n → Prop)
    (hPQ : ∀ n (x : {x // valid n x}), P n x.val ↔ Q n (e n x))
    (hbad : Tendsto (fun n => uniformFraction (fun x => ¬ valid n x)) atTop (nhds 0))
    {L : ℝ} (hP : Tendsto (fun n => uniformFraction (P n)) atTop (nhds L)) :
    Tendsto (fun n => uniformFraction (fun y : Set.range (e n) => Q n y.val)) atTop (nhds L) := by
  let f (n : ℕ) := uniformFraction (P n)
  let g (n : ℕ) := uniformFraction (fun y : Set.range (e n) => Q n y.val)
  have hdiff : Tendsto (fun n => f n - g n) atTop (nhds 0) := by
    apply squeeze_zero_norm _ hbad
    intro n
    let b := Equiv.ofInjective (e n) (e n).injective
    have hrestrict : g n = uniformFraction (fun x : {x // valid n x} => P n x.val) := by
      unfold g uniformFraction
      rw [Nat.card_congr b, Nat.card_congr (b.subtypeEquiv (q := fun y => Q n y.val) (hPQ n))]
    rw [Real.norm_eq_abs, hrestrict]
    exact uniformFraction_restriction_bound (P n) (valid n)
  change Tendsto g atTop (nhds L)
  simpa [sub_sub_cancel, sub_zero, f] using hP.sub hdiff

end Erdos1162
