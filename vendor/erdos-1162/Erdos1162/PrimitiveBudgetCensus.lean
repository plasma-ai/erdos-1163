module

public import Erdos1162.MixedPrimitiveBlockTower
public import Erdos1162.TransitiveSubgroupCount
public import Erdos1162.BoundedRankSubgroups
public import Erdos1162.SubquadraticExponent
public import Erdos1162.TransitiveGeneration
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Schreier

/-!
# Rank and census of primitive budget terminals

Suppose `q` satisfies `BlockOrderLogSublinear`. Among transitive `U ≤ S_w`,
`PrimitiveBudgetTerminal q w U` means `|U| ≤ 2^(q w)` or both `w ≥ 5` and `A_w ≤ U`. For every
`ε > 0`, `primitive_budget_terminal_sublinear_rank` eventually bounds all their ranks by `εw`, and
`primitive_budget_terminal_subquadratic` eventually bounds their number by `2^(εw²)`, using the
count `(w!)^(q w) + 2` as an upper bound for `w ≥ 2`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction

namespace Erdos1162

/-- A labelled transitive family has uniformly sublinear generator rank. -/
def TransitiveFamilySublinearRank (P : (w : ℕ) → Subgroup (Perm (Fin w)) → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ w : ℕ in atTop, ∀ U : Subgroup (Perm (Fin w)),
    IsPretransitive U (Fin w) → P w U → (Group.rank U:ℝ) ≤ ε*w

private theorem rank_of_small_order {w k : ℕ} (U : Subgroup (Perm (Fin w))) (h : Nat.card U ≤ 2^k) :
    Group.rank U ≤ k :=
  (rank_le_natLog_card U).trans ((Nat.log_mono_right h).trans_eq (Nat.log_pow (by decide) _))

private theorem rank_of_natural_alternating {w : ℕ} (hw : 5 ≤ w)
    (U : Subgroup (Perm (Fin w))) (hU : alternatingGroup (Fin w) ≤ U) :
    Group.rank U ≤ 4 := by
  classical
  let : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let x : Fin w := ⟨0,by omega⟩
  let r := finRotate w
  let s := Equiv.swap x (r x)
  have hgen : Subgroup.closure ({r,s} : Set (Perm (Fin w))) = ⊤ :=
    Equiv.Perm.closure_cycle_adjacent_swap (isCycle_finRotate_of_le (by omega))
      (support_finRotate_of_le (by omega)) x
  have hrank : Group.rank (Perm (Fin w)) ≤ 2 := by
    have h := Group.rank_le (S := {r,s}) (by simpa using hgen)
    exact h.trans ((Finset.card_insert_le ..).trans (by simp))
  have hindex : U.index ≤ 2 := Nat.le_of_dvd (by decide)
    (alternatingGroup.index_eq_two (α := Fin w) ▸ Subgroup.index_dvd_of_le hU)
  exact U.rank_le_index_mul_rank.trans (Nat.mul_le_mul hindex hrank)

theorem primitive_budget_terminal_sublinear_rank {q : ℕ → ℕ} (hq : BlockOrderLogSublinear q) :
    TransitiveFamilySublinearRank (PrimitiveBudgetTerminal q) := by
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_ge (4/ε)
  filter_upwards [hq ε hε,eventually_ge_atTop N] with w hw hn
  intro U _ hU
  rcases hU with hs | ⟨hdeg,hnat⟩
  · have hr : (Group.rank U:ℝ) ≤ q w := by exact_mod_cast rank_of_small_order U hs
    have hlog : (1:ℝ) ≤ Nat.log 2 w+1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 w)]
    exact hr.trans ((le_mul_of_one_le_right (by positivity) hlog).trans hw)
  · have h4 : (4:ℝ) ≤ ε*w := by
      have hN' : (N:ℝ) ≤ w := by exact_mod_cast hn
      have he := (div_le_iff₀ hε).mp (hN.trans hN')
      simpa only [mul_comm] using he
    exact (by exact_mod_cast rank_of_natural_alternating hdeg U hnat : (Group.rank U:ℝ) ≤ 4).trans h4

private theorem natural_alternating_eq_or_top {w : ℕ} (hw : 2 ≤ w)
    (U : Subgroup (Perm (Fin w))) (hU : alternatingGroup (Fin w) ≤ U) :
    U = alternatingGroup (Fin w) ∨ U = ⊤ := by
  let : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.mpr hw
  have hdiv : U.index ∣ 2 := alternatingGroup.index_eq_two (α := Fin w) ▸ Subgroup.index_dvd_of_le hU
  rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h | h
  · exact Or.inr (Subgroup.index_eq_one.mp h)
  · left
    have hm := Subgroup.relIndex_mul_index hU
    rw [h,alternatingGroup.index_eq_two] at hm
    exact le_antisymm (Subgroup.relIndex_eq_one.mp (by omega : (alternatingGroup (Fin w)).relIndex U = 1)) hU

private theorem primitive_budget_terminal_card_le (q : ℕ → ℕ) {w : ℕ} (hw : 2 ≤ w) :
    Nat.card {U : Subgroup (Perm (Fin w)) // IsPretransitive U (Fin w) ∧ PrimitiveBudgetTerminal q w U} ≤
      w.factorial^(q w)+2 := by
  classical
  let R := {U : Subgroup (Perm (Fin w)) // Group.rank U ≤ q w}
  let A := {U : Subgroup (Perm (Fin w)) // IsPretransitive U (Fin w) ∧ PrimitiveBudgetTerminal q w U}
  let encode (U : A) : R ⊕ Bool :=
    if h : Nat.card U.val ≤ 2^(q w) then .inl ⟨U.val,rank_of_small_order U.val h⟩
    else .inr (decide (U.val = ⊤))
  let recover : R ⊕ Bool → Subgroup (Perm (Fin w)) :=
    Sum.elim Subtype.val (fun b => if b then ⊤ else alternatingGroup (Fin w))
  have hrec (U : A) : recover (encode U) = U.val := by
    dsimp only [encode]
    split_ifs with hs
    · rfl
    · rcases natural_alternating_eq_or_top hw U.val (U.property.2.resolve_left hs).2 with h | h
      · by_cases ht : U.val = ⊤
        · simp [recover,ht]
        · change (if decide (U.val = ⊤) = true then ⊤ else alternatingGroup (Fin w)) = U.val
          rw [decide_eq_false ht]
          simp [h]
      · simp [recover,h]
  have hcode : Function.Injective encode := fun U V he =>
    Subtype.ext ((hrec U).symm.trans ((congrArg recover he).trans (hrec V)))
  have hcard := Nat.card_le_card_of_injective encode hcode
  have hR : Nat.card R ≤ w.factorial^(q w) := by
    simpa only [Nat.card_perm,Nat.card_fin] using card_subgroup_rank_le_le_pow (Perm (Fin w)) (q w)
  rw [Nat.card_sum,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool] at hcard
  exact hcard.trans (Nat.add_le_add_right hR _)

theorem primitive_budget_terminal_subquadratic {q : ℕ → ℕ} (hq : BlockOrderLogSublinear q) :
    HasSubquadraticExponent (fun w => Nat.card
      {U : Subgroup (Perm (Fin w)) // IsPretransitive U (Fin w) ∧ PrimitiveBudgetTerminal q w U}) := by
  apply hasSubquadraticExponent_of_eventually_le
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_ge (2/ε)
  filter_upwards [hq (ε/2) (by positivity),eventually_ge_atTop (max N 2)] with w hw hn
  have hw₂ : 2 ≤ w := (le_max_right N 2).trans hn
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
  have hNat : w.factorial^(q w) ≤ 2^(q w*w*(Nat.log 2 w+1)) := by
    have hfact : w.factorial ≤ 2^(w*(Nat.log 2 w+1)) := by
      calc
        _ ≤ w^w := Nat.factorial_le_pow w
        _ ≤ (2^(Nat.log 2 w+1))^w := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) w).le _
        _ = _ := by rw [← pow_mul,Nat.mul_comm]
    exact (Nat.pow_le_pow_left hfact _).trans_eq (by rw [← pow_mul]; ring)
  have hpow : (w.factorial:ℝ)^(q w) ≤ (2:ℝ)^((ε/2)*(w:ℝ)^2) := by
    refine (show (w.factorial:ℝ)^(q w) ≤ (2:ℝ)^(q w*w*(Nat.log 2 w+1)) by exact_mod_cast hNat).trans ?_
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) w)]
  have hN' : (N:ℝ) ≤ w := by exact_mod_cast (le_max_left N 2).trans hn
  have htwo : (2:ℝ) ≤ (2:ℝ)^((ε/2)*(w:ℝ)^2) := by
    calc
      (2:ℝ) = (2:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have h := (div_le_iff₀ hε).mp (hN.trans hN')
        have hs : (w:ℝ) ≤ (w:ℝ)^2 := by
          nlinarith only [mul_le_mul_of_nonneg_right hw' (Nat.cast_nonneg (α := ℝ) w)]
        nlinarith only [h,mul_le_mul_of_nonneg_left hs hε.le]
  have hcard := primitive_budget_terminal_card_le q hw₂
  calc
    _ ≤ (w.factorial:ℝ)^(q w)+2 := by exact_mod_cast hcard
    _ ≤ (2:ℝ)^((ε/2)*(w:ℝ)^2) + (2:ℝ)^((ε/2)*(w:ℝ)^2) := add_le_add hpow htwo
    _ ≤ (2:ℝ)^((ε/2)*(w:ℝ)^2) * (2:ℝ)^((ε/2)*(w:ℝ)^2) := by
      rw [← mul_two]
      exact mul_le_mul_of_nonneg_left htwo (by positivity)
    _ = _ := by rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]; congr 1; ring

end Erdos1162
