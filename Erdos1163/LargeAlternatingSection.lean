module

public import Mathlib.Data.Nat.Log
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Erdos1162.BochertMotion
import Erdos1162.OrderFromMotion
import Erdos1162.PyberHighOrder
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Alternating sections of doubly transitive groups

Let `G ≤ Perm X` be doubly transitive with `Alt(X) ≰ G`, and put `L = Nat.log 2 |X|`. If `L ≥ 1300`
and `2^(L / 4) ≤ |Y|`, with natural-number division, no subgroup of `G` admits a homomorphism to
`Perm Y` whose range contains `Alt(Y)` (`not_alternating_le_range_of_two_pretransitive`). The same
conclusion holds when `2^1300 ≤ |X| < |Y|²` (`not_alternating_le_range_of_two_pretransitive_of_sq`).
-/

@[expose] public section

open Equiv MulAction

namespace Erdos1163

/-- A sufficiently large alternating permutation action cannot be an image
of a subgroup of a doubly transitive group omitting its natural alternating
group. A high-order permutation in the image would violate the ambient
element-order bound from Bochert's motion estimate. -/
theorem not_alternating_le_range_of_two_pretransitive {X Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {G : Subgroup (Perm X)}
    (hlog : 1300 ≤ Nat.log 2 (Nat.card X)) (h₂ : IsMultiplyPretransitive G X 2)
    (hAlt : ¬ alternatingGroup X ≤ G)
    (hsize : 2 ^ (Nat.log 2 (Nat.card X) / 4) ≤ Nat.card Y)
    (H : Subgroup G) (f : H →* Perm Y) : ¬ alternatingGroup Y ≤ f.range := by
  classical
  intro hle
  have hX : 0 < Nat.card X := by
    by_contra! h
    have he : Nat.card X = 0 := by omega
    rw [he, Nat.log_zero_right] at hlog
    omega
  let _ : Nonempty X := (Nat.card_pos_iff.mp hX).1
  let i : Fin (2 ^ (Nat.log 2 (Nat.card X) / 4)) ↪ Y :=
    (Fin.castLEEmb hsize).trans (Finite.equivFin Y).symm.toEmbedding
  let j := Perm.viaEmbeddingHom i
  obtain ⟨g, hg, horder⟩ := Erdos1162.PyberHighOrder.high_order_alternating_perm_scaled hlog
  have hmem : j g ∈ alternatingGroup Y := by
    rw [Perm.mem_alternatingGroup] at hg ⊢
    simpa only [j, Perm.viaEmbeddingHom_apply, Perm.viaEmbedding, Perm.sign_extendDomain] using hg
  obtain ⟨a, ha⟩ := hle hmem
  have hdiv := orderOf_map_dvd f a
  rw [ha, orderOf_injective j (Perm.viaEmbeddingHom_injective i)] at hdiv
  have hupper := Erdos1162.OrderFromMotion.orderOf_le_card_pow_of_motion 10
    (Erdos1162.bochert_nat_card_motion_of_two_pretransitive G h₂ hAlt) (a : G)
  rw [Subgroup.orderOf_coe] at hupper
  exact (not_lt_of_ge ((Nat.le_of_dvd (orderOf_pos a) hdiv).trans hupper)) horder

set_option exponentiation.threshold 1300 in
/-- The section obstruction applies when the square of the image degree
exceeds the ambient degree. -/
theorem not_alternating_le_range_of_two_pretransitive_of_sq {X Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {G : Subgroup (Perm X)}
    (hlarge : 2 ^ 1300 ≤ Nat.card X) (h₂ : IsMultiplyPretransitive G X 2)
    (hAlt : ¬ alternatingGroup X ≤ G) (hsize : Nat.card X < (Nat.card Y) ^ 2)
    (H : Subgroup G) (f : H →* Perm Y) : ¬ alternatingGroup Y ≤ f.range := by
  have hX : 0 < Nat.card X := (Nat.two_pow_pos _).trans_le hlarge
  have hlog : 1300 ≤ Nat.log 2 (Nat.card X) :=
    Nat.le_log_of_pow_le (b := 2) (x := 1300) (by decide) hlarge
  refine not_alternating_le_range_of_two_pretransitive hlog h₂ hAlt ?_ H f
  have hpow : (2 ^ (Nat.log 2 (Nat.card X) / 4)) ^ 2 ≤ Nat.card X := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.pow_log_le_self _ hX.ne')
  by_contra! h
  exact (not_lt_of_ge (hpow.trans hsize.le)) (Nat.pow_lt_pow_left h (by decide))

end Erdos1163
