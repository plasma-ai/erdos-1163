module

public import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Generating tuples under strict subgroup growth

`SubgroupGrowth G p` says that every proper inclusion of subgroups `A < B` has `p |A| ≤ |B|`. For
such a finite group with `p ≥ 2` and `p^b ≤ |G| < p^(b+1)`, `generatingTuples_card_lower_of_growth`
shows that at least `p^(b(b-1))` ordered `b`-tuples generate `G`.
-/

@[expose] public section

namespace Erdos1162

variable {G : Type*} [Group G] [Finite G] {p b : ℕ}

/-- A minimum ratio of orders for proper inclusions of subgroups. -/
def SubgroupGrowth (G : Type*) [Group G] (p : ℕ) : Prop :=
  ∀ ⦃A B : Subgroup G⦄, A < B → p * Nat.card A ≤ Nat.card B

private lemma many_choices (hp : 2 ≤ p) (hlo : p ^ b ≤ Nat.card G)
    (grow : SubgroupGrowth G p) (hb : 0 < b) (A : Subgroup G) :
    p ^ (b - 1) ≤ Nat.card {y : G // A = ⊤ ∨ y ∉ A} := by
  classical
  let := Fintype.ofFinite G
  by_cases hA : A = ⊤
  · have hc : Nat.card {y : G // A = ⊤ ∨ y ∉ A} = Nat.card G :=
      Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => Or.inl hA))
    rw [hc]
    exact (Nat.pow_le_pow_right (by omega : 0 < p) (Nat.sub_le b 1)).trans hlo
  · have hproper : A < ⊤ := lt_top_iff_ne_top.mpr hA
    have hsize : 2 * Nat.card A ≤ Nat.card G := by
      simpa only [Subgroup.card_top] using (Nat.mul_le_mul_right (Nat.card A) hp).trans (grow hproper)
    have htwice : 2 * p ^ (b - 1) ≤ Nat.card G := calc
      _ ≤ p * p ^ (b - 1) := Nat.mul_le_mul_right _ hp
      _ = p ^ b := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hb]
      _ ≤ _ := hlo
    have hadd : Nat.card {y : G // y ∉ A} + Nat.card A = Nat.card G := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
      exact Nat.sub_add_cancel (Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun x => x ∈ A)))
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun _ => or_iff_right hA))]
    omega

private abbrev TupleGroup {k : ℕ} (f : Fin k → G) := Subgroup.closure (Set.range f)

private abbrev LargeTuple (G : Type*) [Group G] (p k : ℕ) :=
  {f : Fin k → G // p ^ k ≤ Nat.card (TupleGroup f)}

omit [Finite G] in
private lemma large_cons (hp : 2 ≤ p) (hlo : p ^ b ≤ Nat.card G) (grow : SubgroupGrowth G p)
    {k : ℕ} (hk : k < b)
    (f : LargeTuple G p k) {y : G} (hy : TupleGroup f.1 = ⊤ ∨ y ∉ TupleGroup f.1) :
    p ^ (k + 1) ≤ Nat.card (TupleGroup (Fin.cons y f.1)) := by
  let A := TupleGroup f.1
  let B := TupleGroup (Fin.cons y f.1)
  have hle : A ≤ B := by
    apply Subgroup.closure_mono
    rw [Fin.range_cons]
    exact Set.subset_insert _ _
  change p ^ (k + 1) ≤ Nat.card B
  rcases hy with h | h
  · have hB : B = ⊤ := top_unique (h ▸ hle)
    rw [hB, Subgroup.card_top]
    exact (Nat.pow_le_pow_right (by omega : 0 < p) hk).trans hlo
  · have hyB : y ∈ B := Subgroup.subset_closure ⟨0, Fin.cons_zero _ _⟩
    have hlt : A < B := lt_of_le_of_ne hle fun he => h (show y ∈ A from he.symm ▸ hyB)
    calc p ^ (k + 1) = p * p ^ k := by rw [pow_succ, mul_comm]
      _ ≤ p * Nat.card A := Nat.mul_le_mul_left _ f.2
      _ ≤ Nat.card B := grow hlt

private lemma large_count_step (hp : 2 ≤ p) (hlo : p ^ b ≤ Nat.card G) (grow : SubgroupGrowth G p)
    {k : ℕ} (hk : k < b) :
    Nat.card (LargeTuple G p k) * p ^ (b - 1) ≤ Nat.card (LargeTuple G p (k + 1)) := by
  classical
  let := Fintype.ofFinite (LargeTuple G p k)
  let choices := fun (f : LargeTuple G p k) => {y : G // TupleGroup f.1 = ⊤ ∨ y ∉ TupleGroup f.1}
  let append : (f : LargeTuple G p k) × choices f → LargeTuple G p (k + 1) :=
    fun ⟨f, y⟩ => ⟨Fin.cons y.1 f.1, large_cons hp hlo grow hk f y.2⟩
  have hinj : Function.Injective append := by
    rintro ⟨f, y⟩ ⟨f', y'⟩ he
    have he' := congrArg Subtype.val he
    have hff : f = f' := by
      apply Subtype.ext
      funext i
      exact congrFun he' i.succ
    subst f'
    have hyy : y = y' := Subtype.ext (congrFun he' 0)
    cases hyy
    rfl
  calc
    _ = ∑ _ : LargeTuple G p k, p ^ (b - 1) := by simp [Nat.card_eq_fintype_card]
    _ ≤ ∑ f : LargeTuple G p k, Nat.card (choices f) := Finset.sum_le_sum fun f _ =>
      many_choices hp hlo grow (by omega) (TupleGroup f.1)
    _ = Nat.card ((f : LargeTuple G p k) × choices f) := Nat.card_sigma.symm
    _ ≤ _ := Nat.card_le_card_of_injective append hinj

/-- If strict subgroup growth has factor at least `p` and the group's order
is between `p^b` and `p^(b+1)`, many ordered `b`-tuples generate the group. -/
theorem generatingTuples_card_lower_of_growth (hp : 2 ≤ p)
    (hlo : p ^ b ≤ Nat.card G) (hhi : Nat.card G < p ^ (b + 1))
    (grow : SubgroupGrowth G p) :
    p ^ (b * (b - 1)) ≤ Nat.card {f : Fin b → G // Subgroup.closure (Set.range f) = ⊤} := by
  have hcount (k : ℕ) (hk : k ≤ b) : (p ^ (b - 1)) ^ k ≤ Nat.card (LargeTuple G p k) := by
    induction k with
    | zero =>
      let f : Fin 0 → G := Fin.elim0
      have hf : p ^ 0 ≤ Nat.card (TupleGroup f) := by
        rw [pow_zero]
        have hpos := Nat.card_pos (α := TupleGroup f)
        omega
      let : Nonempty (LargeTuple G p 0) := ⟨f, hf⟩
      rw [pow_zero]
      have hpos := Nat.card_pos (α := LargeTuple G p 0)
      omega
    | succ k ih =>
      rw [pow_succ]
      exact (Nat.mul_le_mul_right _ (ih (by omega))).trans (large_count_step hp hlo grow hk)
  have he : LargeTuple G p b ≃ {f : Fin b → G // Subgroup.closure (Set.range f) = ⊤} := by
    apply Equiv.subtypeEquivRight
    intro f
    constructor
    · intro h
      by_contra hproper
      have hg := grow (lt_top_iff_ne_top.mpr hproper)
      rw [Subgroup.card_top] at hg
      have hlarge := (Nat.mul_le_mul_left p h).trans hg
      rw [mul_comm, ← pow_succ] at hlarge
      omega
    · intro hf
      rw [show TupleGroup f = ⊤ from hf, Subgroup.card_top]
      exact hlo
  calc p ^ (b * (b - 1)) = (p ^ (b - 1)) ^ b := by rw [← pow_mul, Nat.mul_comm]
       _ ≤ Nat.card (LargeTuple G p b) := hcount b le_rfl
       _ = _ := Nat.card_congr he

end Erdos1162
