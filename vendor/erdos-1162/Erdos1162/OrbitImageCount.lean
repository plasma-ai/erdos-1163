module

public import Erdos1162.AbelianOrbitCover
public import Erdos1162.OrbitLabelCount
import Mathlib.Data.SetLike.Fintype
import Mathlib.Tactic

/-!
# Abelian permutation groups covered by orbit images

For `f : Fin n → Fin n`, `ComponentChoices f` assigns each fibre a permutation subgroup of rank at
most `⌊log₂ n⌋`. `componentChoices_card_bound` bounds the number of assignments by
`2^(24n)·n^(badPointCount f·⌊log₂ n⌋)`. For `n > 0`, `exists_abelian_images` places every abelian
subgroup of `S_n` in the image under `imageRealize` of an abelian `ImageProduct` for some orbit
label map, with each component group of order at most the maximum of one and its fibre size.
-/

@[expose] public section

namespace Erdos1162.AbelianOrbit

/-- Record the groups generated independently on the labeled fibers. -/
abbrev ComponentChoices {n : ℕ} (f : Fin n → Fin n) :=
  ∀ i, {K : Subgroup (Equiv.Perm (Fiber f i)) // Group.rank K ≤ Nat.log 2 n}

private theorem card_small_fiber_groups {α : Type*} [Finite α] (hm : Nat.card α ≤ 4) :
    Nat.card (Subgroup (Equiv.Perm α)) ≤ 2 ^ (24 : ℕ) := by
  classical
  let := Fintype.ofFinite α
  let toSet (K : Subgroup (Equiv.Perm α)) := (K : Set (Equiv.Perm α))
  have hi : Function.Injective toSet := SetLike.coe_injective
  have hc := Nat.card_le_card_of_injective toSet hi
  have hc : Nat.card (Subgroup (Equiv.Perm α)) ≤ 2^(Nat.card α).factorial := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_perm] using hc
  exact hc.trans (Nat.pow_le_pow_right (by decide) (Nat.factorial_le hm))

/-- A pair or quartet fiber costs only a fixed factor to label. Other fibers
can be recorded by a logarithmic number of tuples supported on those points. -/
theorem componentChoices_card_bound {n : ℕ} (f : Fin n → Fin n) :
    Nat.card (ComponentChoices f) ≤ 2^(24*n) *
      n^(badPointCount f * Nat.log 2 n) := by
  classical
  let m (i : Fin n) := Nat.card (Fiber f i)
  let b (i : Fin n) := if m i = 2 ∨ m i = 4 then 0 else m i
  have h (i : Fin n) :
      Nat.card {K : Subgroup (Equiv.Perm (Fiber f i)) // Group.rank K ≤ Nat.log 2 n} ≤
      2^24 * n^(b i * Nat.log 2 n) := by
    by_cases hgood : m i = 2 ∨ m i = 4
    · have hb : b i = 0 := if_pos hgood
      simp only [hb, Nat.zero_mul, pow_zero, Nat.mul_one]
      exact (Finite.card_subtype_le _).trans (card_small_fiber_groups (by change m i ≤ 4; omega))
    · have hm : m i ≤ n := by simpa only [Nat.card_fin] using Finite.card_subtype_le (fun x => f x = i)
      have hc := card_subgroup_rank_le_le_pow (Equiv.Perm (Fiber f i)) (Nat.log 2 n)
      rw [Nat.card_perm] at hc
      have hb : b i = m i := if_neg hgood
      rw [hb, pow_mul]
      exact hc.trans ((Nat.pow_le_pow_left ((m i).factorial_le_pow.trans (Nat.pow_le_pow_left hm _)) _).trans
        (Nat.le_mul_of_pos_left _ (by decide)))
  rw [Nat.card_pi]
  calc
    _ ≤ ∏ i, 2 ^ 24 * n ^ (b i * Nat.log 2 n) := Finset.prod_le_prod' (fun i _ => h i)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul]
      simp only [Finset.card_univ, Fintype.card_fin, ← pow_mul]
      rfl


/-- The group of independent choices from specified orbit images. -/
abbrev ImageProduct {n : ℕ} {f : Fin n → Fin n} (c : ComponentChoices f) := ∀ i, (c i).val

def imageRealize {n : ℕ} {f : Fin n → Fin n} (c : ComponentChoices f) : ImageProduct c →* Equiv.Perm (Fin n) :=
  (combine f).comp {
    toFun := fun g i => (g i).val
    map_one' := rfl
    map_mul' := fun _ _ => rfl }

/-- Every abelian permutation group is covered by an abelian product of regular orbit images. -/
theorem exists_abelian_images {n : ℕ} (hn : 0 < n) (H : Subgroup (Equiv.Perm (Fin n)))
    [IsMulCommutative H] : ∃ (f : Fin n → Fin n) (c : ComponentChoices f),
      IsOrbitLabel f ∧ IsMulCommutative (ImageProduct c) ∧
      (∀ i, Nat.card (c i).val ≤ max 1 (Nat.card (Fiber f i))) ∧ H ≤ (imageRealize c).range := by
  let f := label H
  let L (i : Fin n) := (restrict H i).range
  have hr (i : Fin n) : Nat.card (L i) ≤ max 1 (Nat.card (Fiber f i)) := by
    by_cases h : Nonempty (Fiber f i)
    · exact (card_range_le_fiber H (regularOrbitImages_of_commutative H) i h.some).trans (le_max_right ..)
    · let := not_nonempty_iff.mp h
      rw [Nat.card_unique (α := L i)]
      exact le_max_left ..
  have hd (i : Fin n) : Group.rank (L i) ≤ Nat.log 2 n :=
    (rank_le_natLog_card _).trans (Nat.log_mono_right ((hr i).trans (max_le hn (by
      simpa only [Nat.card_fin] using Finite.card_subtype_le (fun x => f x = i)) )))
  let c : ComponentChoices f := fun i => ⟨L i, hd i⟩
  refine ⟨f, c, ?_, ?_, hr, ?_⟩
  · intro x
    change (Quotient.mk _ (Quotient.mk _ x).out).out = (Quotient.mk _ x).out
    rw [Quotient.out_eq]
  · apply IsMulCommutative.of_comm
    intro x y
    funext i
    obtain ⟨a, ha⟩ := (x i).property
    obtain ⟨b, hb⟩ := (y i).property
    apply Subtype.ext
    change (x i).val * (y i).val = (y i).val * (x i).val
    rw [← ha, ← hb, ← map_mul, ← map_mul, mul_comm' a b]
  · intro x hx
    let s : ImageProduct c := fun i => ⟨restrict H i ⟨x, hx⟩, ⟨⟨x, hx⟩,rfl⟩⟩
    exact ⟨s, Equiv.ext fun _ => rfl⟩

end Erdos1162.AbelianOrbit
