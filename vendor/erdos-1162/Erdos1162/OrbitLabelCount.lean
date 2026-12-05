module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Counting orbit label maps

Defines `IsOrbitLabel f` by `f (f i) = f i` for every `i`, and `badPointCount f` as the number of
points in fibres of size other than two or four. For `n > 0`, `card_functions_fixing_at_least`
bounds maps `Fin n → Fin n` fixing at least `k` points by `2^n·n^(n-k)`, and
`card_idempotent_labels_with_bad_count` bounds orbit label maps with `b` bad points by
`2^n·n^(n-⌊(n-b)/4⌋)` using natural subtraction. `binary_orbit_dimension_deficit` gives `16a ≤ 8m`
for `2^a ≤ m`, improved to `16a+m ≤ 8m` for `m ∉ {2,4}`.
-/

@[expose] public section

namespace Erdos1162.AbelianOrbit

/-- A map fixing at least `k` points is encoded by its set of fixed points and
its values on the complement. -/
theorem card_functions_fixing_at_least (n k : ℕ) (hn : 0 < n) :
    Nat.card {f : Fin n → Fin n // k ≤ (Finset.univ.filter (fun x => f x = x)).card}
      ≤ 2^n * n^(n-k) := by
  classical
  let A := {f : Fin n → Fin n // k ≤ (Finset.univ.filter (fun x => f x = x)).card}
  let B := {S : Finset (Fin n) // k ≤ S.card}
  let F (S : B) := {x : Fin n // x ∉ S.val} → Fin n
  let code (x : A) : (S : B) × F S :=
    ⟨⟨Finset.univ.filter (fun i => x.val i = i), x.property⟩, fun i => x.val i.val⟩
  let decode (y : (S : B) × F S) (i : Fin n) := if h : i ∈ y.1.val then i else y.2 ⟨i,h⟩
  have hd (x : A) : decode (code x) = x.val := by
    funext i
    dsimp [decode, code]
    split_ifs with h
    · exact (Finset.mem_filter.mp h).2.symm
    · rfl
  have hi : Function.Injective code := fun x y h =>
    Subtype.ext ((hd x).symm.trans ((congrArg decode h).trans (hd y)))
  have hf (s : B) : Nat.card (F s) ≤ n^(n-k) := by
    have hc : Nat.card {x : Fin n // x ∉ s.val} = n - s.val.card := by
      simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    rw [Nat.card_fun, hc, Nat.card_fin]
    exact Nat.pow_le_pow_right hn (Nat.sub_le_sub_left s.property n)
  have hb : Nat.card B ≤ 2^n := (Finite.card_subtype_le (fun s : Finset (Fin n) => k ≤ s.card)).trans_eq (by
    simp [Nat.card_eq_fintype_card])
  calc
    _ ≤ Nat.card ((S : B) × F S) := Nat.card_le_card_of_injective _ hi
    _ = ∑ S, Nat.card (F S) := Nat.card_sigma
    _ ≤ ∑ _S : B, n^(n-k) := Finset.sum_le_sum fun s _ => hf s
    _ = Nat.card B * _ := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _ hb


/-- Each chosen orbit representative labels itself. -/
def IsOrbitLabel {n : ℕ} (f : Fin n → Fin n) : Prop := ∀ i, f (f i) = f i

noncomputable def badPointCount {n : ℕ} (f : Fin n → Fin n) : ℕ :=
  ∑ i : Fin n, let m := Nat.card {x // f x = i}; if m = 2 ∨ m = 4 then 0 else m

/-- Every pair or quartet consumes at most four points for its orbit representative. -/
theorem card_le_four_mul_fixed_add_bad {n : ℕ} (f : Fin n → Fin n) (hf : IsOrbitLabel f) :
    n ≤ (4 : ℕ) * (Finset.univ.filter (fun x => f x = x)).card + badPointCount f := by
  classical
  let m (i : Fin n) := Nat.card {x // f x = i}
  have hsum : ∑ i, m i = n := (Nat.card_sigma.symm.trans (Nat.card_congr (Equiv.sigmaFiberEquiv f))).trans (Nat.card_fin n)
  have hp (i : Fin n) : m i ≤ (if f i = i then 4 else 0) +
      (if m i = 2 ∨ m i = 4 then 0 else m i) := by
    by_cases h : m i = 2 ∨ m i = 4
    · have hm : 0 < Nat.card {x // f x = i} := by change 0 < m i; omega
      let ⟨x,hx⟩ := Classical.choice (Nat.card_pos_iff.mp hm).1
      have hi : f i = i := by simpa only [hx] using hf x
      rw [if_pos hi, if_pos h]
      omega
    · rw [if_neg h]
      omega
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)
  rw [hsum, Finset.sum_add_distrib] at hs
  have hfix : (∑ i : Fin n, if f i = i then 4 else 0) =
      4 * (Finset.univ.filter (fun i => f i = i)).card := by simp [Finset.sum_ite, Nat.mul_comm]
  rw [hfix] at hs
  exact hs


/-- Small 2-groups of regular permutations attain the maximal binary dimension only
at orbit sizes two and four. At every other size there is a uniform linear saving. -/
theorem binary_orbit_dimension_deficit {a m : ℕ} (h : 2^a ≤ m) :
    (16 : ℕ)*a + (if m=2 ∨ m=4 then 0 else m) ≤ (8 : ℕ)*m := by
  by_cases ha : a < 3
  · interval_cases a <;> split_ifs <;> norm_num at h ⊢ <;> omega
  · replace ha : 3 ≤ a := by omega
    have hlarge : 16*a ≤ 7 * 2^a := by
      induction a, ha using Nat.le_induction with
      | base => decide
      | succ a ha ih =>
        rw [pow_succ (2 : ℕ)]
        omega
    split_ifs <;> omega


theorem card_idempotent_labels_with_bad_count {n : ℕ} (hn : 0 < n) (b : ℕ) :
    Nat.card {f : Fin n → Fin n // IsOrbitLabel f ∧ badPointCount f = b} ≤
      2 ^ n * n ^ (n - (n-b)/4) := by
  classical
  let A := {f : Fin n → Fin n // IsOrbitLabel f ∧ badPointCount f = b}
  let T := {f : Fin n → Fin n //
    (n-b)/4 ≤ (Finset.univ.filter (fun i => f i = i)).card}
  let e (x : A) : T :=
    ⟨x.val, by
      have hh := card_le_four_mul_fixed_add_bad x.val x.property.1
      rw [x.property.2] at hh
      omega⟩
  exact (Nat.card_le_card_of_injective e (fun _ _ h => Subtype.ext (congrArg (fun v : T => v.val) h))).trans
    (card_functions_fixing_at_least n _ hn)


theorem badPointCount_le {n : ℕ} (f : Fin n → Fin n) : badPointCount f ≤ n := by
  have hs : ∑ i : Fin n, Nat.card {x // f x = i} = n :=
    Nat.card_sigma.symm.trans ((Nat.card_congr (Equiv.sigmaFiberEquiv f)).trans (Nat.card_fin n))
  calc
    _ ≤ ∑ i : Fin n, Nat.card {x // f x = i} := by
      apply Finset.sum_le_sum
      intro i _
      dsimp
      split <;> omega
    _ = _ := hs

end Erdos1162.AbelianOrbit
