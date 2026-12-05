module

public import Erdos1162.OrderComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Transfer of order events from configurations to subgroups

`uniformFraction_complement` computes the fraction of the complement of an event.
`subgroup_order_limit_of_count_ratio` shows that an order-preserving injection of an asymptotically
full set of configurations into the subgroups of `S_n`, with total counts of ratio tending to one,
transfers the limit of every order event from the uniform configuration law to the uniform law on
subgroups.
-/

public section

open Filter

namespace Erdos1162

theorem uniformFraction_complement {α : Type*} [Finite α] [Nonempty α]
    (P : α → Prop) : uniformFraction (fun x => ¬ P x) = 1 - uniformFraction P := by
  classical
  have h : (Nat.card {x // P x} : ℝ) + Nat.card {x // ¬ P x} = Nat.card α := by
    exact_mod_cast (Nat.card_sum (α := {x // P x}) (β := {x // ¬ P x})).symm.trans
      (Nat.card_congr (Equiv.sumCompl P))
  have hd : (Nat.card α : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  unfold uniformFraction
  field_simp
  linarith

/-- An order-preserving injection from an asymptotically full set of configurations
transfers every order event once the total counts have ratio tending to one. -/
theorem subgroup_order_limit_of_count_ratio
    {C : ℕ → Type*} [∀ n, Finite (C n)] [∀ n, Nonempty (C n)]
    (valid : (n : ℕ) → C n → Prop) (order : (n : ℕ) → C n → ℕ)
    (realize : ∀ n, {x // valid n x} ↪ Subgroup (Equiv.Perm (Fin n)))
    (horder : ∀ n (x : {x // valid n x}), order n x.1 = Nat.card (realize n x))
    (hinvalid : Tendsto (fun n => uniformFraction (fun x => ¬ valid n x)) atTop (nhds 0))
    (hcount : Tendsto (fun n => (Nat.card (C n) : ℝ) /
      Nat.card (Subgroup (Equiv.Perm (Fin n)))) atTop (nhds 1))
    (event : ℕ → ℕ → Prop) {L : ℝ}
    (hmodel : Tendsto (fun n => uniformFraction (fun x => event n (order n x)))
      atTop (nhds L)) :
    Tendsto (fun n => fraction n (fun H => event n (Nat.card H))) atTop (nhds L) := by
  let canonical (n : ℕ) := Set.range (realize n)
  let equiv (n : ℕ) := Equiv.ofInjective (realize n) (realize n).injective
  apply subgroup_order_limit_of_configuration_equiv valid (fun n H => H ∈ canonical n)
    equiv order horder hinvalid _ event hmodel
  have hvalid : Tendsto (fun n => uniformFraction (valid n)) atTop (nhds 1) := by
    simp_rw [uniformFraction_complement] at hinvalid
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinvalid
  have hcanon : Tendsto (fun n => fraction n (fun H => H ∈ canonical n)) atTop (nhds 1) := by
    convert hvalid.mul hcount using 1
    · funext n
      have hd : (Nat.card (C n) : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
      unfold fraction uniformFraction
      rw [← Nat.card_congr (equiv n)]
      field_simp
    · simp
  convert (tendsto_const_nhds (x := (1 : ℝ))).sub hcanon using 1
  · funext n
    let _ : Finite (Subgroup (Equiv.Perm (Fin n))) :=
      Finite.of_injective (fun H : Subgroup (Equiv.Perm (Fin n)) => (H : Set (Equiv.Perm (Fin n))))
        SetLike.coe_injective
    exact uniformFraction_complement _
  · simp

end Erdos1162
