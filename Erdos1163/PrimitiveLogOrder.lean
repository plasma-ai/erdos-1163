module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Erdos1162.NumberedGroup
import Erdos1162.PrimitiveOrderDichotomy
import Mathlib.Data.Finite.Perm
import Mathlib.Tactic.Ring

/-!
# Logarithmic order bound for primitive groups

Some `C > 0` bounds the order of every primitive permutation group `Q` on a finite set `X` with
`Alt(X) ≰ Q`. Writing `d = |X|`, the bound is `|Q| ≤ 2^(C * (Nat.sqrt d + 1) * (Nat.log 2 d + 1)^2)`
(`primitive_card_le_sqrt_log`). The result on `Fin d` (`primitive_card_le_sqrt_log_fin`) transfers
to `X` by relabelling.
-/

@[expose] public section

open Equiv Filter MulAction Erdos1162

namespace Erdos1163

private theorem primitive_order_budget_le_sqrt_log (d : ℕ) (hd : 0 < d) :
    4 * primitiveOrderBudget d ≤ 16 * (Nat.sqrt d + 1) * (Nat.log 2 d + 1)^2 := by
  have hsqrt : 2^(Nat.log 2 d / 2) ≤ Nat.sqrt d := by
    apply Nat.le_sqrt'.mpr
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans
      (Nat.pow_log_le_self 2 hd.ne')
  calc
    _ = 16 * 2^(Nat.log 2 d / 2) * (Nat.log 2 d + 1)^2 := by
      unfold primitiveOrderBudget
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hsqrt.trans (Nat.le_succ _)))

/-- The explicit binary-logarithmic order bound for primitive permutation
groups on a labelled set that omit its natural alternating group. -/
theorem primitive_card_le_sqrt_log_fin :
    ∃ C : ℕ, 0 < C ∧ ∀ (d : ℕ) (Q : Subgroup (Perm (Fin d))),
      IsPreprimitive Q (Fin d) → ¬ alternatingGroup (Fin d) ≤ Q →
      Nat.card Q ≤ 2^(C * (Nat.sqrt d + 1) * (Nat.log 2 d + 1)^2) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (two_pretransitive_order_le_budget.and (eventually_ge_atTop 5))
  let C := max N.factorial 16
  refine ⟨C, (show 0 < 16 by decide).trans_le (le_max_right _ _), ?_⟩
  intro d Q hprim hA
  by_cases hd : d < N
  · have hcard := Nat.card_le_card_of_injective (Subtype.val : Q → Perm (Fin d))
      Subtype.val_injective
    rw [Nat.card_perm, Nat.card_fin] at hcard
    have hC : C ≤ C * (Nat.sqrt d + 1) * (Nat.log 2 d + 1)^2 :=
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
        (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))
    exact hcard.trans (Nat.lt_two_pow_self (n := d.factorial)).le |>.trans
      (Nat.pow_le_pow_right (by decide)
        ((Nat.factorial_le hd.le).trans ((le_max_left _ _).trans hC)))
  · have hlarge := hN d (Nat.le_of_not_gt hd)
    let : IsPreprimitive Q (Fin d) := hprim
    have horder : Nat.card Q ≤ 2^(4 * primitiveOrderBudget d) := by
      by_cases htwo : IsMultiplyPretransitive Q (Fin d) 2
      · exact (hlarge.1 Q htwo hA).trans (Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)))
      · have hd3 : 3 ≤ Fintype.card (Fin d) := by
          rw [Fintype.card_fin]
          exact (by decide : 3 ≤ 5).trans hlarge.2
        have hb := babai_card_le_of_uniprimitive (G := Q) hd3 htwo
        rw [Nat.card_fin] at hb
        exact hb.trans (babai_power_le_primitive_order_budget d)
    have hdpos : 0 < d := (by decide : 0 < 5).trans_le hlarge.2
    exact horder.trans (Nat.pow_le_pow_right (by decide)
      ((primitive_order_budget_le_sqrt_log d hdpos).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _)))))

/-- Relabelling preserves the explicit order bound and the exclusion of the
natural alternating group. -/
theorem primitive_card_le_sqrt_log :
    ∃ C : ℕ, 0 < C ∧ ∀ (X : Type) [Fintype X] [DecidableEq X]
      (Q : Subgroup (Perm X)), IsPreprimitive Q X → ¬ alternatingGroup X ≤ Q →
      Nat.card Q ≤ 2^(C * (Nat.sqrt (Nat.card X) + 1) * (Nat.log 2 (Nat.card X) + 1)^2) := by
  obtain ⟨C, hC, hfin⟩ := primitive_card_le_sqrt_log_fin
  refine ⟨C, hC, ?_⟩
  intro X _ _ Q hprim hA
  let e := Finite.equivFin X
  have hAlabel : ¬ alternatingGroup (Fin (Nat.card X)) ≤ numberedGroup Q e := by
    intro hle
    apply hA
    intro σ hσ
    obtain ⟨q, hq⟩ := hle (e.altCongrHom ⟨σ, hσ⟩).property
    change e.permCongrHom q.val = e.permCongrHom σ at hq
    exact (e.permCongrHom.injective hq) ▸ q.property
  rw [← card_numberedGroup (G := Q) (e := e)]
  exact hfin _ _ ((isPreprimitive_numberedGroup_iff (e := e)).mpr hprim) hAlabel

end Erdos1163

/-- info: 'Erdos1163.primitive_card_le_sqrt_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.primitive_card_le_sqrt_log
