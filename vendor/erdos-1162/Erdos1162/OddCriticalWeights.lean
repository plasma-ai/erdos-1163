module

public import Erdos1162.OddCriticalProfileTransfer

/-!
# Weighted transfer from odd to even critical profiles

`odd_profile_weighted_transfer` bounds a weighted sum over odd profiles of a nonnegative function of
`oddProfileToEven p` by `2(R+1)` times the corresponding weighted sum over even profiles.
`even_weight_sum_le_odd` shows that the total even profile weight is at most the total odd profile
weight.
-/

@[expose] public section

namespace Erdos1162

theorem odd_profile_weighted_transfer (R : ℕ) (f : ↥(profileFiber R false) → ℝ)
    (hf : ∀ q, 0 ≤ f q) :
    (∑ p : ↥(profileFiber R true), profileWeight p.val * f (oddProfileToEven p)) ≤
      2*((R:ℝ)+1)*∑ q : ↥(profileFiber R false), profileWeight q.val * f q := by
  classical
  let E (q : ↥(profileFiber R false)) := profileWeight q.val * f q
  let O (p : ↥(profileFiber R true)) := profileWeight p.val * f (oddProfileToEven p)
  have hb (s : Bool) : (∑ p ∈ Finset.univ.filter (fun p : ↥(profileFiber R true) => p.val.2 = s), O p) ≤
      ((R:ℝ)+1)*∑ q, E q := by
    let T := Finset.univ.filter (fun p : ↥(profileFiber R true) => p.val.2 = s)
    have hi : Set.InjOn (oddProfileToEven (R := R)) (T : Set _) := by
      intro a ha b hb h
      exact oddProfileToEven_injective_of_marker_eq ((Finset.mem_filter.mp ha).2.trans
        (Finset.mem_filter.mp hb).2.symm) h
    calc
      _ ≤ ∑ p ∈ T, ((R:ℝ)+1)*E (oddProfileToEven p) := by
        apply Finset.sum_le_sum
        intro p _
        exact (mul_le_mul_of_nonneg_right (oddProfileToEven_weight_le p) (hf _)).trans_eq (mul_assoc ..)
      _ = ((R:ℝ)+1)*∑ q ∈ T.image oddProfileToEven, E q := by
        rw [Finset.sum_image hi, Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun q _ _ => mul_nonneg (profileWeight_pos _).le (hf _)) (by positivity)
  change (∑ p, O p) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun p : ↥(profileFiber R true) => p.val.2 = true)]
  have hfalse := hb false
  simp only [Bool.not_eq_true]
  exact (add_le_add (hb true) hfalse).trans_eq (by dsimp [E]; ring)

theorem even_weight_sum_le_odd (R : ℕ) :
    (∑ p ∈ profileFiber R false, profileWeight p) ≤ ∑ p ∈ profileFiber R true, profileWeight p :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hp => mem_profileFiber.mpr ⟨fun _ => rfl, (mem_profileFiber.mp hp).2⟩)
    (fun p _ _ => (profileWeight_pos p).le)

end Erdos1162
