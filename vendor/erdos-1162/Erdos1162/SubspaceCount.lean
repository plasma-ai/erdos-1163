module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Counting binary subspaces by rank

`binaryRankCount R k` counts the `k`-dimensional subspaces of `𝔽₂^R`. For `k ≤ R`, counting
independent tuples by their span gives
`binaryRankCount R k · ∏_{i<k}(2^k - 2^i) = ∏_{i<k}(2^R - 2^i)` (`binaryRankCount_frames`). For
`k < R`, `binaryRankCount_succ` relates the counts in ranks `k` and `k + 1`, and
`card_binarySubspace_rank_event` sums the rank counts satisfying a predicate.
-/

@[expose] public section

namespace Erdos1162

/-- The number of actual binary subspaces of rank `k` in dimension `R`. -/
noncomputable def binaryRankCount (R k : ℕ) : ℕ :=
  Nat.card {S : Submodule (ZMod 2) (Fin R → ZMod 2) // Module.finrank (ZMod 2) S = k}

private abbrev RankSpace (R k : ℕ) :=
  {S : Submodule (ZMod 2) (Fin R → ZMod 2) // Module.finrank (ZMod 2) S = k}

private abbrev Frame (k : ℕ) (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] :=
  {v : Fin k → V // LinearIndependent (ZMod 2) v}

private def forgetSpace {R k : ℕ} (p : (S : RankSpace R k) × Frame k S.1) :
    Frame k (Fin R → ZMod 2) :=
  ⟨p.1.1.subtype ∘ p.2.1, p.2.2.map' _ (by simp)⟩

private theorem span_forgetSpace {R k : ℕ} (p : (S : RankSpace R k) × Frame k S.1) :
    Submodule.span (ZMod 2) (Set.range (forgetSpace p).1) = p.1.1 := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (p.2.1 i).2
  · simpa [p.1.2] using finrank_span_eq_card (forgetSpace p).2

private theorem forgetSpace_bijective (R k : ℕ) :
    Function.Bijective (forgetSpace (R := R) (k := k)) := by
  constructor
  · rintro ⟨S, v⟩ ⟨T, w⟩ he
    have hST : S = T := Subtype.ext <|
      (span_forgetSpace ⟨S, v⟩).symm.trans <|
        (congrArg (fun (f : Frame k (Fin R → ZMod 2)) =>
          Submodule.span (ZMod 2) (Set.range f.1)) he).trans (span_forgetSpace ⟨T, w⟩)
    subst T
    have hvw : v = w := by
      apply Subtype.ext
      funext i
      exact Subtype.ext (congrFun (congrArg Subtype.val he) i)
    cases hvw
    rfl
  · intro f
    let S : RankSpace R k := ⟨Submodule.span (ZMod 2) (Set.range f.1),
      by simpa using finrank_span_eq_card f.2⟩
    let v : Fin k → S.1 := fun i => ⟨f.1 i, Submodule.subset_span ⟨i, rfl⟩⟩
    exact ⟨⟨S, v, LinearIndependent.of_comp S.1.subtype f.2⟩, rfl⟩

/-- Count independent `k`-tuples first by span and then by successive vectors. -/
theorem binaryRankCount_frames (R k : ℕ) (hk : k ≤ R) :
    binaryRankCount R k * (∏ i : Fin k, (2 ^ k - 2 ^ i.val)) =
      ∏ i : Fin k, (2 ^ R - 2 ^ i.val) := by
  classical
  let : Finite (Submodule (ZMod 2) (Fin R → ZMod 2)) :=
    Finite.of_injective (fun S => (S : Set (Fin R → ZMod 2))) SetLike.coe_injective
  let := Fintype.ofFinite (RankSpace R k)
  have h (S : RankSpace R k) :
      Nat.card (Frame k S.1) = ∏ i : Fin k, (2 ^ k - 2 ^ i.val) := by
    simpa [S.2] using card_linearIndependent (K := ZMod 2) (V := S.1) (k := k) S.2.ge
  have hf := Nat.card_congr (Equiv.ofBijective _ (forgetSpace_bijective R k))
  rw [Nat.card_sigma] at hf
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card] at hf
  apply hf.trans
  simpa using card_linearIndependent (K := ZMod 2) (V := Fin R → ZMod 2)
    (k := k) (by simpa using hk)

private theorem adjacent_of_frame_products (R k u v : ℕ) (hk : k < R)
    (hu : u * (∏ i : Fin k, (2 ^ k - 2 ^ i.val : ℕ)) = ∏ i : Fin k, (2 ^ R - 2 ^ i.val : ℕ))
    (hv : v * (∏ i : Fin (k + 1), (2 ^ (k + 1) - 2 ^ i.val : ℕ)) =
      ∏ i : Fin (k + 1), (2 ^ R - 2 ^ i.val : ℕ)) :
    v * (2 ^ (k + 1) - 1) = u * (2 ^ (R - k) - 1) := by
  let d := ∏ i : Fin k, (2 ^ k - 2 ^ i.val : ℕ)
  have hd : 0 < d := by
    apply Finset.prod_pos
    intro i _
    exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) i.isLt)
  have h₁ : (∏ i : Fin (k + 1), (2 ^ (k + 1) - 2 ^ i.val : ℕ)) =
      (2 ^ (k + 1) - 1) * (2 ^ k * d) := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ 2 k, pow_succ 2 (_ : Fin k).val]
    simpa [d, mul_comm, Finset.prod_mul_distrib, Nat.mul_sub] using
      (show (2 ^ k * 2 - 1) * (∏ i : Fin k, ((2 ^ k - 2 ^ i.val) * 2 : ℕ)) =
        (2 ^ k * 2 - 1) * ((∏ i : Fin k, (2 ^ k - 2 ^ i.val : ℕ)) * 2 ^ k) by
        rw [Finset.prod_mul_distrib]; simp)
  have h₂ : (∏ i : Fin (k + 1), (2 ^ R - 2 ^ i.val : ℕ)) =
      (u * d) * (2 ^ k * (2 ^ (R - k) - 1)) := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_last, Fin.val_castSucc]
    rw [← hu]
    change u * d * (2 ^ R - 2 ^ k) = _
    congr 1
    rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hk.le]
  have hp : 0 < 2 ^ k * d := Nat.mul_pos (by positivity) hd
  apply Nat.eq_of_mul_eq_mul_right hp
  rw [h₁, h₂] at hv
  calc
    v * (2 ^ (k + 1) - 1) * (2 ^ k * d) = v * ((2 ^ (k + 1) - 1) * (2 ^ k * d)) := by ac_rfl
    _ = (u * d) * (2 ^ k * (2 ^ (R - k) - 1)) := hv
    _ = u * (2 ^ (R - k) - 1) * (2 ^ k * d) := by ac_rfl

/-- Adjacent rank counts satisfy the binary Gaussian coefficient recurrence. -/
theorem binaryRankCount_succ (R k : ℕ) (hk : k < R) :
    binaryRankCount R (k + 1) * (2 ^ (k + 1) - 1) =
      binaryRankCount R k * (2 ^ (R - k) - 1) :=
  adjacent_of_frame_products R k _ _ hk (binaryRankCount_frames R k hk.le)
    (binaryRankCount_frames R (k + 1) hk)

/-- Decompose a uniform subspace event into its rank fibers. -/
theorem card_binarySubspace_rank_event (R : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    Nat.card {S : Submodule (ZMod 2) (Fin R → ZMod 2) // P (Module.finrank (ZMod 2) S)} =
      ∑ k ∈ (Finset.range (R + 1)).filter P, binaryRankCount R k := by
  classical
  let : Finite (Submodule (ZMod 2) (Fin R → ZMod 2)) :=
    Finite.of_injective (fun S => (S : Set (Fin R → ZMod 2))) SetLike.coe_injective
  let := Fintype.ofFinite (Submodule (ZMod 2) (Fin R → ZMod 2))
  let rank := fun S : Submodule (ZMod 2) (Fin R → ZMod 2) => Module.finrank (ZMod 2) S
  have hrank (S) : rank S < R + 1 := Nat.lt_succ_of_le (by simpa [rank] using S.finrank_le)
  have hevent (S) : rank S ∈ (Finset.range (R + 1)).filter P ↔ P (rank S) := by
    simp [hrank S]
  simpa only [binaryRankCount, Nat.card_eq_fintype_card, Fintype.card_subtype, hevent]
    using (Finset.sum_card_fiberwise_eq_card_filter Finset.univ
      ((Finset.range (R + 1)).filter P) rank).symm

end Erdos1162
