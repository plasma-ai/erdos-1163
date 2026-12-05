module

public import Erdos1163.PrimitiveSimpleOrder
import Erdos1163.AlternatingAutomorphismOrder
import Erdos1163.AlternatingIndex
import Erdos1163.PrimitiveSocleConjugation

/-!
# Reducing the simple-group order bound to nonalternating families

The hypothesis `NonalternatingSimpleOrderBound C` requires each centerless finite simple group `T`
outside the alternating family to admit `m ≥ 2` bounding its proper subgroup indices from below,
with `primeWeight |T| + primeWeight |Out(T)| ≤ C*m`. Assuming such a `C` exists,
`exists_simpleOrderBound_of_nonalternating` gives `SimpleOrderBound C'` for some `C'` by treating
alternating groups separately. Under the same assumption, `logCount n ≤ K * √(n/log n)` for some
`K > 0` and all sufficiently large `n`
(`distinct_order_count_upper_of_nonalternating_simple_order`).
-/

@[expose] public section

namespace Erdos1163

/-- The weight bound needed for centerless finite simple groups outside the
alternating family. The witness is a lower bound on every proper subgroup index. -/
def NonalternatingSimpleOrderBound (C : ℕ) : Prop :=
  ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T], IsCenterFree T →
    (¬∃ a : ℕ, 5 ≤ a ∧ Nonempty (T ≃* alternatingGroup (Fin a))) →
    ∃ m : ℕ, 2 ≤ m ∧ (∀ J : Subgroup T, J ≠ ⊤ → m ≤ J.index) ∧
      primeWeight (Nat.card T) + primeWeight (MulAut.conj : T →* MulAut T).range.index ≤ C * m

/-- Alternating factors use their exact factorial orders and a uniform
outer-automorphism bound, reducing the simple-group input to the other families. -/
theorem exists_simpleOrderBound_of_nonalternating (h : ∃ C, NonalternatingSimpleOrderBound C) :
    ∃ C, SimpleOrderBound C := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨B, hB⟩ := alternating_automorphism_order_bound
  refine ⟨C + B, ?_⟩
  intro T _ _ _ hT
  by_cases hA : ∃ a : ℕ, 5 ≤ a ∧ Nonempty (T ≃* alternatingGroup (Fin a))
  · obtain ⟨a, ha, ⟨e⟩⟩ := hA
    refine ⟨a, by omega, ?_, Or.inl ⟨a, ha, le_rfl, ⟨e⟩, ?_⟩⟩
    · intro J hJ
      have hi := J.index_map_equiv e
      have hne : J.map e.toMonoidHom ≠ ⊤ := by
        intro he
        apply hJ
        apply Subgroup.index_eq_one.mp
        change (J.map e.toMonoidHom).index = J.index at hi
        rw [he, Subgroup.index_top] at hi
        exact hi.symm
      exact (alternating_index_ge_degree ha _ hne).trans_eq hi
    · let A := alternatingGroup (Fin a)
      have hAc : IsCenterFree A := by
        intro x hx
        apply Subgroup.mem_bot.mp
        rw [← alternatingGroup.center_eq_bot (by simpa using (show 4 ≤ a by omega)),
          Subgroup.mem_center_iff]
        exact fun y => (hx y).symm
      rw [innerIndex_congr e hT hAc]
      let I := (MulAut.conj : A →* MulAut A).range
      have hIo : I.index * Nat.card A = Nat.card (MulAut A) := by
        rw [← card_innerAutomorphisms hAc]
        exact I.index_mul_card
      have hi : I.index ≤ B := Nat.le_of_mul_le_mul_right (hIo ▸ hB a ha) Nat.card_pos
      exact (primeWeight_le_sub_one I.index).trans
        ((Nat.sub_le _ _).trans (hi.trans
          ((Nat.le_add_left B C).trans (Nat.le_mul_of_pos_right _ (by omega)))))
  · obtain ⟨m, hm, hind, hw⟩ := hC T hT hA
    exact ⟨m, hm, hind, Or.inr (hw.trans (Nat.mul_le_mul_right _ (Nat.le_add_right C B)))⟩

/-- The matching upper bound follows from the weight bound on the
nonalternating finite simple families. -/
theorem distinct_order_count_upper_of_nonalternating_simple_order {C : ℕ}
    (h : NonalternatingSimpleOrderBound C) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n ≥ N,
      logCount n ≤ K * Real.sqrt ((n : ℝ) / Real.log n) := by
  obtain ⟨_, hB⟩ := exists_simpleOrderBound_of_nonalternating ⟨C, h⟩
  exact distinct_order_count_upper_of_simple_order hB

end Erdos1163
