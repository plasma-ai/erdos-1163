module

public import Erdos1163.OrderDecompositionArithmetic
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Erdos1162.NumberedGroup
import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.Ring

/-!
# Order decompositions of primitive factors

For primitive `Q ≤ Perm X` of degree `d = |X| ≥ 2`, `PrimitiveFactorOrderDecomposition B` requires
budget `B*(d-1)` for `|N|` whenever `N ◁ P ◁ Q`. If `d ≥ 5` and `Alt(X) ≤ Q`, then `|N|` is `1`,
`d!/2` or `2*(d!/2)` (`card_subnormal_factor_of_alternating_le`). Assuming
`PrimitivePrimeWeightBound C`, which requires `primeWeight |Q| ≤ C*d` when `Alt(X) ≰ Q`, gives
`PrimitiveFactorOrderDecomposition (2*C+24)`
(`primitiveFactorOrderDecomposition_of_primitive_weight`).
-/

@[expose] public section

namespace Erdos1163

/-- A uniform decomposition budget for subgroups normal in normal subgroups
of primitive permutation groups. -/
def PrimitiveFactorOrderDecomposition (B : ℕ) : Prop :=
  ∀ {X : Type} [Finite X] {N P Q : Subgroup (Equiv.Perm X)},
    2 ≤ Nat.card X → MulAction.IsPreprimitive Q X →
    N ≤ P → P ≤ Q → (N.subgroupOf P).Normal → (P.subgroupOf Q).Normal →
    OrderDecomposition (B * (Nat.card X - 1)) (Nat.card N)

/-- A linear bound on the prime weight in primitive actions that omit
the alternating group on their underlying points. -/
def PrimitivePrimeWeightBound (C : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (Q : Subgroup (Equiv.Perm X)),
    2 ≤ Nat.card X → MulAction.IsPreprimitive Q X →
    ¬ alternatingGroup X ≤ Q → primeWeight (Nat.card Q) ≤ C * Nat.card X

/-- The bound on subgroups of `Equiv.Perm (Fin d)` gives the bound on any finite set. -/
theorem primitivePrimeWeightBound_of_fin {C : ℕ}
    (hweight : ∀ (d : ℕ) (Q : Subgroup (Equiv.Perm (Fin d))),
      2 ≤ d → MulAction.IsPreprimitive Q (Fin d) →
      ¬ alternatingGroup (Fin d) ≤ Q → primeWeight (Nat.card Q) ≤ C * d) :
    PrimitivePrimeWeightBound C := by
  intro X _ _ Q hd hprim hA
  let e := Finite.equivFin X
  have hAlabel : ¬ alternatingGroup (Fin (Nat.card X)) ≤
      Erdos1162.numberedGroup Q e := by
    intro hle
    apply hA
    intro σ hσ
    obtain ⟨q, hq⟩ := hle (e.altCongrHom ⟨σ, hσ⟩).property
    change e.permCongrHom q.val = e.permCongrHom σ at hq
    exact (e.permCongrHom.injective hq) ▸ q.property
  rw [← Erdos1162.card_numberedGroup (G := Q) (e := e)]
  exact hweight _ _ hd ((Erdos1162.isPreprimitive_numberedGroup_iff (G := Q) (e := e)).mpr hprim) hAlabel

private theorem eq_alternating_or_top {X : Type} [Fintype X] [DecidableEq X] [Nontrivial X]
    {Q : Subgroup (Equiv.Perm X)} (hQ : alternatingGroup X ≤ Q) :
    Q = alternatingGroup X ∨ Q = ⊤ := by
  have hi : Q.index ∣ 2 := by
    simpa only [alternatingGroup.index_eq_two] using Subgroup.index_dvd_of_le hQ
  rcases (Nat.dvd_prime Nat.prime_two).mp hi with hi | hi
  · exact Or.inr (Subgroup.index_eq_one.mp hi)
  · exact Or.inl (Equiv.Perm.eq_alternatingGroup_of_index_eq_two hi)

private theorem normal_factor_cases {X : Type} [Fintype X] [DecidableEq X] [Nontrivial X]
    (hd : 5 ≤ Nat.card X) {N P : Subgroup (Equiv.Perm X)}
    (hNP : N ≤ P) (hN : (N.subgroupOf P).Normal) (hP : P = alternatingGroup X ∨ P = ⊤) :
    N = ⊥ ∨ N = alternatingGroup X ∨ N = ⊤ := by
  rcases hP with rfl | rfl
  · let := hN
    rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top hd
      (N := N.subgroupOf (alternatingGroup X)) with hb | ht
    · exact Or.inl ((Subgroup.subgroupOf_eq_bot.mp hb).eq_bot_of_le hNP)
    · exact Or.inr (Or.inl (le_antisymm hNP (Subgroup.subgroupOf_eq_top.mp ht)))
  · let : N.Normal := Subgroup.normalizer_eq_top_iff.mp
      (top_le_iff.mp ((Subgroup.normal_subgroupOf_iff_le_normalizer hNP).mp hN))
    rcases N.bot_or_nontrivial with hb | hnt
    · exact Or.inl hb
    · exact Or.inr (eq_alternating_or_top (Equiv.Perm.alternatingGroup_le_of_normal hd hnt))

private theorem factorial_orderDecomposition {B d R : ℕ}
    (hd : 2 ≤ d) (hB : d ≤ B) (hR : 0 < R) (hw : primeWeight R ≤ B) :
    OrderDecomposition B (R * (d.factorial / 2)) := by
  exact ⟨1, R, fun _ => d, fun _ => hd, hR,
    by rw [Fin.prod_univ_one], by simpa only [Fin.sum_univ_one] using hB, hw⟩

/-- A subgroup normal in a normal subgroup of a group containing the
alternating group has trivial, alternating, or symmetric order. -/
theorem card_subnormal_factor_of_alternating_le {X : Type} [Fintype X] [DecidableEq X]
    {N P Q : Subgroup (Equiv.Perm X)} (hd : 5 ≤ Nat.card X)
    (hA : alternatingGroup X ≤ Q) (hNP : N ≤ P) (hPQ : P ≤ Q)
    (hN : (N.subgroupOf P).Normal) (hP : (P.subgroupOf Q).Normal) :
    Nat.card N = 1 ∨ Nat.card N = (Nat.card X).factorial / 2 ∨
      Nat.card N = 2 * ((Nat.card X).factorial / 2) := by
  let _ : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain hb | hP' := normal_factor_cases hd hPQ hP (eq_alternating_or_top hA)
  · have hNb : N = ⊥ := le_bot_iff.mp (hb ▸ hNP)
    left
    rw [hNb, Subgroup.card_bot]
  · obtain hNb | hNa | hNt := normal_factor_cases hd hNP hN hP'
    · left
      rw [hNb, Subgroup.card_bot]
    · right
      left
      rw [hNa, nat_card_alternatingGroup]
    · right
      right
      rw [hNt, Subgroup.card_top, ← two_mul_nat_card_alternatingGroup, nat_card_alternatingGroup]

/-- A subgroup normal in a normal subgroup of a primitive group admits
the factorization with a budget proportional to the degree minus one. -/
theorem orderDecomposition_of_primitive_factor {C : ℕ} (hweight : PrimitivePrimeWeightBound C)
    {X : Type} [Finite X] {N P Q : Subgroup (Equiv.Perm X)}
    (hd : 2 ≤ Nat.card X) (hprim : MulAction.IsPreprimitive Q X)
    (hNP : N ≤ P) (hPQ : P ≤ Q) (hN : (N.subgroupOf P).Normal)
    (hP : (P.subgroupOf Q).Normal) :
    OrderDecomposition ((2 * C + 24) * (Nat.card X - 1)) (Nat.card N) := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let B := (2 * C + 24) * (Nat.card X - 1)
  have hdB : Nat.card X ≤ B :=
    (show Nat.card X ≤ 2 * (Nat.card X - 1) by omega).trans
      (Nat.mul_le_mul_right _ (by omega))
  have h24B : 24 ≤ B := by
    calc
      24 = 24 * 1 := by simp
      _ ≤ 24 * (Nat.card X - 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ B := Nat.mul_le_mul_right _ (by omega)
  by_cases hA : alternatingGroup X ≤ Q
  · by_cases hd5 : 5 ≤ Nat.card X
    · rcases card_subnormal_factor_of_alternating_le hd5 hA hNP hPQ hN hP with he | he | he
      · rw [he]
        exact OrderDecomposition.one B
      · rw [he, ← Nat.one_mul ((Nat.card X).factorial / 2)]
        exact factorial_orderDecomposition hd hdB (by decide) (by simp)
      · rw [he]
        exact factorial_orderDecomposition hd hdB (by decide)
          (primeWeight_two.le.trans (by omega))
    · apply OrderDecomposition.of_primeWeight_le Nat.card_pos
      have hdiv : Nat.card N ∣ 24 := by
        have hNdiv := N.card_subgroup_dvd_card
        rw [Nat.card_perm] at hNdiv
        exact hNdiv.trans (Nat.factorial_dvd_factorial (show Nat.card X ≤ 4 by omega))
      exact (primeWeight_le_of_dvd (by decide) hdiv).trans
        ((primeWeight_le_sub_one 24).trans ((Nat.sub_le _ _).trans h24B))
  · apply OrderDecomposition.of_primeWeight_le Nat.card_pos
    calc
      primeWeight (Nat.card N) ≤ primeWeight (Nat.card Q) :=
        primeWeight_le_of_dvd Nat.card_pos.ne' (Subgroup.card_dvd_of_le (hNP.trans hPQ))
      _ ≤ C * Nat.card X := hweight X Q hd hprim hA
      _ ≤ C * (2 * (Nat.card X - 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = (2 * C) * (Nat.card X - 1) := by ring
      _ ≤ B := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

/-- A primitive prime-weight bound supplies a primitive factor decomposition
budget. -/
theorem primitiveFactorOrderDecomposition_of_primitive_weight {C : ℕ}
    (hweight : PrimitivePrimeWeightBound C) : PrimitiveFactorOrderDecomposition (2 * C + 24) := by
  intro X _ N P Q hd hprim hNP hPQ hN hP
  exact orderDecomposition_of_primitive_factor hweight hd hprim hNP hPQ hN hP

end Erdos1163
