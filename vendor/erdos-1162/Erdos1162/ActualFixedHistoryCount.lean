module

public import Erdos1162.ActualNormalWordTerminal
import Mathlib.Tactic

/-!
# Telescoping count along a fixed normal word history

`PositiveEpiBound` bounds the epimorphism count at a deletion step by a common multiplier `P` times
the exponential of the quadratic cost difference, in base two. Assume `P ≥ 1`, admissibility passes
to suffixes, and each admissible nonempty step satisfies terminal Case I or `PositiveEpiBound`. For
an admissible word of permutation 2-groups with normal history terms, `t` columns, `0 < n i ≤ C` and
total degree at most `B`, `card_fixed_history` bounds the canonical fibre by
`P^t · 2^(quadraticCost n + terminalError C B)`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped BigOperators

namespace Erdos1162.ActualNormalWordHistory


/-- The quadratic term in the count uses the original physical widths. -/
def quadraticCost {t : ℕ} (n : Fin t → ℕ) : ℝ := ((∑ i, n i : ℕ) : ℝ)^2/16

/-- A positive step must bound epimorphisms for each actual normalized suffix,
with one multiplier independent of the suffix and the chosen history. -/
def PositiveEpiBound {t : ℕ} (F : Fin (t+1) → Type) [∀ i, Group (F i)] [∀ i, Finite (F i)]
    (n : Fin (t+1) → ℕ) (R : ChainSystem F) (hR : ∀ i, (R.chain i 0).Normal) (P : ℝ) : Prop :=
  let : (R.chain 0 0).Normal := hR 0
  let Ns := currentTailNormals F R hR
  let : ∀ i, (Ns i).val.Normal := fun i => (Ns i).property
  ∀ J : canonicalFibre (TailFactors F) (suffixChainSystem F R),
    (Nat.card {f : J.val.map (coordinateQuotientHom Ns) →* F 0 ⧸ R.chain 0 0 //
      Function.Surjective f} : ℝ) ≤
      P*(2 : ℝ)^(quadraticCost n-quadraticCost (fun i : Fin t => n i.succ))

/-- A uniform bound in the literal epimorphism sum bounds the positive history step. -/
theorem card_history_positive_step {t : ℕ} (F : Fin (t+1) → Type)
    [∀ i, Group (F i)] [∀ i, Finite (F i)] (n : Fin (t+1) → ℕ)
    (R : ChainSystem F) (hR : ∀ i, (R.chain i 0).Normal) (P : ℝ)
    (hE : PositiveEpiBound F n R hR P) :
    (Nat.card (canonicalFibre F R) : ℝ) ≤
      P*(2 : ℝ)^(quadraticCost n-quadraticCost (fun i : Fin t => n i.succ))*
        Nat.card (canonicalFibre (TailFactors F) (suffixChainSystem F R)) := by
  classical
  let S := canonicalFibre (TailFactors F) (suffixChainSystem F R)
  let : Fintype S := Fintype.ofFinite _
  let : (R.chain 0 0).Normal := hR 0
  let Ns := currentTailNormals F R hR
  let : ∀ i, (Ns i).val.Normal := fun i => (Ns i).property
  let B := P*(2 : ℝ)^(quadraticCost n-quadraticCost (fun i : Fin t => n i.succ))
  have hh : (Nat.card (canonicalFibre F R) : ℝ) ≤
      (((∑ J : S, Nat.card {f : J.val.map (coordinateQuotientHom Ns) →*
        F 0 ⧸ R.chain 0 0 // Function.Surjective f}) : ℕ) : ℝ) :=
    by exact_mod_cast card_history_step F R hR
  rw [Nat.cast_sum] at hh
  calc
    _ ≤ ∑ _ : S, B := hh.trans (Finset.sum_le_sum fun J _ => hE J)
    _ = _ := by
      change (∑ _ : S, B) = B * (Nat.card S : ℝ)
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,mul_comm]

/-- A history condition may depend on the original labelled permutation factors. -/
abbrev BinaryHistoryCondition :=
  ∀ {t : ℕ} (n : Fin t → ℕ) (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))),
    ChainSystem (fun i => ↥(U i)) → Prop

/-- The cost of the terminal Case I estimate at the initial physical degree. -/
def terminalError (C B : ℕ) : ℝ :=
  ((3+2^(2^C)+C^2 : ℕ) : ℝ)*B*Real.logb 2 ((B : ℝ)+2)

private theorem terminalError_nonneg (C B : ℕ) : 0 ≤ terminalError C B := by
  unfold terminalError
  apply mul_nonneg (by positivity)
  apply Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
  linarith [Nat.cast_nonneg (α := ℝ) B]

private theorem terminalError_mono (C : ℕ) {b B : ℕ} (h : b ≤ B) :
    terminalError C b ≤ terminalError C B := by
  have hR : (b : ℝ) ≤ B := by exact_mod_cast h
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by positivity : (0:ℝ) < (b:ℝ)+2)
    (show (b:ℝ)+2 ≤ (B:ℝ)+2 by linarith only [hR])
  have hlog0 := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (show (1:ℝ) ≤ (b:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) b])
  exact mul_le_mul (mul_le_mul_of_nonneg_left hR (by positivity)) hlog hlog0 (by positivity)

/-- Positive steps telescope in the physical quadratic term. The terminal
bound and the initial degree budget are kept fixed throughout the same history. -/
theorem card_fixed_history (C B : ℕ) (P : ℝ) (hP : 1 ≤ P)
    (admissible : BinaryHistoryCondition)
    (hclose : ∀ {t : ℕ} (n : Fin (t+1) → ℕ)
      (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (R : ChainSystem (fun i => ↥(U i))),
      admissible n U R → admissible (fun i => n i.succ) (fun i => U i.succ)
        (suffixChainSystem (fun i => ↥(U i)) R))
    (hlocal : ∀ {t : ℕ} (n : Fin (t+1) → ℕ)
      (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (R : ChainSystem (fun i => ↥(U i)))
      (hR : ∀ i m, (R.chain i m).Normal), admissible n U R →
      (∀ i, 0 < n i) → (∀ i, n i ≤ C) → (∀ i, IsPGroup 2 (U i)) → (∑ i,n i) ≤ B →
      TerminalCaseI (fun i => ↥(U i)) n R (fun i => hR i 0) ∨
        PositiveEpiBound (fun i => ↥(U i)) n R (fun i => hR i 0) P) :
    ∀ (t : ℕ) (n : Fin t → ℕ) (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i))))
      (R : ChainSystem (fun i => ↥(U i))),
      (∀ i m, (R.chain i m).Normal) → admissible n U R →
      (∀ i, 0 < n i) → (∀ i, n i ≤ C) → (∀ i, IsPGroup 2 (U i)) → (∑ i,n i) ≤ B →
      (Nat.card (canonicalFibre (fun i => ↥(U i)) R) : ℝ) ≤
        P^t*(2 : ℝ)^(quadraticCost n+terminalError C B) := by
  classical
  intro t
  induction t with
  | zero =>
    intro n U R _ _ _ _ _ _
    let : Subsingleton ((i : Fin 0) → U i) := ⟨fun _ _ => funext fun i => Fin.elim0 i⟩
    have hc : Nat.card (canonicalFibre (fun i => ↥(U i)) R) ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.mpr inferInstance
    have hreal : (Nat.card (canonicalFibre (fun i => ↥(U i)) R) : ℝ) ≤ 1 := by exact_mod_cast hc
    rw [pow_zero,one_mul]
    exact hreal.trans (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2)
      (add_nonneg (by unfold quadraticCost; positivity) (terminalError_nonneg C B)))
  | succ t ih =>
    intro n U R hR ha hpos hcut hU hb
    let F := fun i => ↥(U i)
    let Ns := fun i : Fin t => n i.succ
    rcases hlocal n U R hR ha hpos hcut hU hb with hI | hE
    · have hc := card_history_caseI n C U hU hpos hcut R (fun i => hR i 0) hI
      have he : (2 : ℝ)^(quadraticCost n + terminalError C (∑ i,n i)) ≤
          (2 : ℝ)^(quadraticCost n+terminalError C B) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [terminalError_mono C hb])
      exact hc.trans (he.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hP)))
    · have hstep := card_history_positive_step F n R (fun i => hR i 0) P hE
      have hbTail : (∑ i : Fin t, Ns i) ≤ B := by
        change (∑ i : Fin t, n i.succ) ≤ B
        rw [Fin.sum_univ_succ] at hb
        omega
      have ht := ih Ns (fun i => U i.succ) (suffixChainSystem F R)
        (fun i m => hR i.succ m.succ) (hclose n U R ha) (fun i => hpos i.succ)
        (fun i => hcut i.succ) (fun i => hU i.succ) hbTail
      apply hstep.trans
      apply (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq
      have he : (2 : ℝ)^(quadraticCost n-quadraticCost Ns)*
          (2 : ℝ)^(quadraticCost Ns+terminalError C B) =
          (2 : ℝ)^(quadraticCost n+terminalError C B) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
      calc
        _ = (P^t*P)*((2 : ℝ)^(quadraticCost n-quadraticCost Ns)*
            (2 : ℝ)^(quadraticCost Ns+terminalError C B)) := by ring
        _ = _ := by rw [← pow_succ,he]

/-- info: 'Erdos1162.ActualNormalWordHistory.card_fixed_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_fixed_history

end Erdos1162.ActualNormalWordHistory
