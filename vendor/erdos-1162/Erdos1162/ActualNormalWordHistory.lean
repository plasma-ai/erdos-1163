module

public import Erdos1162.ChainSystem
public import Erdos1162.SubgroupSignature
public import Erdos1162.BoundedBinaryOrbitCount
import Mathlib.Data.List.GetD

/-!
# History chain systems of subdirect subgroups

For a subdirect subgroup `H` of a product of `t` factors, `historyChainSystem F H e` records, in
coordinate order `e`, the images of elements trivial on the other retained coordinates. If each
factor has order at most `K` and a key assigning an ordering and chain system to each subgroup has
at most `B` members in each fibre, `card_le_of_history_fibres` bounds the number of subdirect
subgroups by `t! (t+1)^((2^K)t) B`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace Erdos1162.ActualNormalWordHistory


variable {t : ℕ} (F : Fin t → Type) [∀ i, Group (F i)]

/-- The coordinate image after forcing all other retained coordinates to be
trivial. The omitted coordinates are those already deleted from the word. -/
def isolated (H : SubdirectFamily F) (S : Finset (Fin t)) (i : Fin t) : Subgroup (F i) :=
  imageOver H.val i {j | j ∉ S ∨ j = i}

theorem mem_isolated (H : SubdirectFamily F) (S : Finset (Fin t)) (i : Fin t) (x : F i) :
    x ∈ isolated F H S i ↔
      ∃ h : H.val, h.val i = x ∧ ∀ j ∈ S, j ≠ i → h.val j = 1 := by
  rw [isolated,mem_imageOver]
  constructor
  · rintro ⟨h,hh,rfl,hU⟩
    exact ⟨⟨h,hh⟩,rfl,fun j hj hji => hU j (by simp [hj,hji])⟩
  · rintro ⟨h,rfl,hh⟩
    refine ⟨h.val,h.property,rfl,fun j hj => ?_⟩
    simp only [Set.mem_ofPred_eq,not_or,not_not] at hj
    exact hh j hj.1 hj.2

theorem isolated_normal (H : SubdirectFamily F) (S : Finset (Fin t)) (i : Fin t) :
    (isolated F H S i).Normal :=
  imageOver_normal (H.property i) _

theorem isolated_antitone (H : SubdirectFamily F) (i : Fin t) :
    Antitone (fun S => isolated F H S i) := by
  intro S T hST
  apply imageOver_mono
  intro j hj
  simp only [Set.mem_ofPred_eq] at hj ⊢
  exact hj.imp (fun hn hS => hn (hST hS)) id

/-- The labels that `e` places at position `m` or later: `R(e, m) = {i | m ≤ e⁻¹ i}`. -/
def laterLabels (e : Equiv.Perm (Fin t)) (m : ℕ) : Finset (Fin t) :=
  Finset.univ.filter fun i => m ≤ ((e⁻¹ i : Fin t) : ℕ)

/-- A label lies in `R(e, m)` exactly when `e` places it at position `m` or later. -/
@[simp]
theorem mem_laterLabels (e : Equiv.Perm (Fin t)) (m : ℕ) (i : Fin t) :
    i ∈ laterLabels e m ↔ m ≤ ((e⁻¹ i : Fin t) : ℕ) := by
  simp [laterLabels]

theorem laterLabels_antitone (e : Equiv.Perm (Fin t)) : Antitone (laterLabels e) := by
  intro m n hmn i hi
  exact (mem_laterLabels e m i).mpr (hmn.trans ((mem_laterLabels e n i).mp hi))

/-- The history chain system of `H` along `e`: its term at `m` in coordinate `i` is the image
in `F i` of the elements of `H` that are trivial at the labels in `R(e, m)` other than `i`. -/
def historyChainSystem (H : SubdirectFamily F) (e : Equiv.Perm (Fin t)) : ChainSystem F where
  chain i m := isolated F H (laterLabels e m) i
  monotone_chain i _ _ hmn := isolated_antitone F H i (laterLabels_antitone e (Fin.le_def.mp hmn))

/-- The terms of the history chain system are the images over `R(e, m)`. -/
@[simp]
theorem historyChainSystem_chain (H : SubdirectFamily F) (e : Equiv.Perm (Fin t)) (i m : Fin t) :
    (historyChainSystem F H e).chain i m = isolated F H (laterLabels e m) i :=
  rfl

/-- Every term of a history chain system is a normal subgroup of its factor. -/
theorem historyChainSystem_chain_normal (H : SubdirectFamily F) (e : Equiv.Perm (Fin t))
    (i m : Fin t) : ((historyChainSystem F H e).chain i m).Normal :=
  isolated_normal F H _ i

variable [∀ i, Finite (F i)]

abbrev Key := Equiv.Perm (Fin t) × ChainSystem F

/-- Summing a fixed-history bound uses the menu of orders and monotone
chains once, without a repeated charge after each deletion. -/
theorem card_le_of_history_fibres (key : SubdirectFamily F → Key F) (K : ℕ) (B : ℝ)
    (hB₀ : 0 ≤ B)
    (hK : ∀ i, Nat.card (F i) ≤ K)
    (hB : ∀ q, (Nat.card {H : SubdirectFamily F // key H = q} : ℝ) ≤ B) :
    (Nat.card (SubdirectFamily F) : ℝ) ≤ (t.factorial*(t+1)^((2^K)*t) : ℕ)*B := by
  classical
  let : ∀ q, Fintype {H : SubdirectFamily F // key H = q} := fun _ => Fintype.ofFinite _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv key),Nat.card_sigma,Nat.cast_sum]
  calc
    _ ≤ ∑ _q : Key F, B := Finset.sum_le_sum (fun q _ => hB q)
    _ = (Fintype.card (Key F) : ℝ)*B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      rw [← Nat.card_eq_fintype_card]
      exact_mod_cast card_perm_prod_chainSystem_le F hK) hB₀

end Erdos1162.ActualNormalWordHistory

/-- info: 'Erdos1162.ActualNormalWordHistory.card_le_of_history_fibres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.ActualNormalWordHistory.card_le_of_history_fibres
