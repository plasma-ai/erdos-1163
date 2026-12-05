module

public import Erdos1162.ElementaryEightSaturationData

/-!
# Saturation of head-three stable submodules

A stable submodule `B` of `BitVec 3 → ℤ/2` with `|B| = 8 |augmentation B|` is row 27 or row 45 of
the checked table (`head_three_rows`). If `B ≤ E` are stable, `B` satisfies this head-three
condition, and the displacements of `E` under four distinct translations lie in the augmentation of
`B`, then `B = E` (`regular_saturation`).
-/

@[expose] public section

namespace Erdos1162.ElementaryEightModule

def HeadCertificate.isHigh {n : ℕ} : HeadCertificate n → Bool
  | .low _ => false
  | .high _ _ => true

theorem regularHeadTag : ∀ i : Fin 47,
    (regularHeads i).isHigh = decide (i = 27 ∨ i = 45) := by
  decide +kernel

/-- The head-three condition restricts the stable submodule to the two indicated masks. -/
theorem head_three_rows (B : Submodule K V) (hB : Stable B)
    (hhead : Nat.card B = 8*Nat.card (augmentation B)) :
    ∃ i : Fin 47, (i = 27 ∨ i = 45) ∧ ∀ v, maskHas (regularRows i).mask v ↔ decode v ∈ B := by
  obtain ⟨i,hi⟩ := regular_submodule_row B hB
  have hc := regularHeads_checked i
  cases he : regularHeads i with
  | low gs =>
    rw [he] at hc
    exact ((Nat.ne_of_lt (lowHeadCheck_sound (regularRows i) gs hc hi)) hhead).elim
  | high annihilators ps =>
    have h := regularHeadTag i
    rw [he,HeadCertificate.isHigh] at h
    exact ⟨i, of_decide_eq_true h.symm, hi⟩

/-- If four distinct translations have all their displacements in the augmentation
of a head-three stable submodule, the stable upper module equals that submodule. -/
theorem regular_saturation {B E : Submodule (ZMod 2) (BitVec 3 → ZMod 2)}
    (hB : Stable B) (hE : Stable E) (hBE : B ≤ E)
    (hhead : Nat.card B = 8*Nat.card (augmentation B))
    (D : Set (BitVec 3)) (hD : 4 ≤ Nat.card D)
    (haug : ∀ g ∈ D, ∀ v ∈ E, (fun i => v (g ^^^ i) + v i) ∈ augmentation B) : B = E := by
  obtain ⟨i,hi⟩ := regular_submodule_row B hB
  obtain ⟨j,hj⟩ := regular_submodule_row E hE
  exact saturation_of_checked_heads regularCertifiedRows i j (regularHeads i) (regularHeads_checked i)
    hBE hhead hi hj D hD haug

/-- info: 'Erdos1162.ElementaryEightModule.regular_saturation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms regular_saturation

end Erdos1162.ElementaryEightModule
