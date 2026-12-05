module

public import Erdos1162.MatchedDihedral
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Bitwise
import Lean.Elab.Tactic.Omega

/-!
# Numbering of the matched dihedral group

Numbers the dihedral block by `Fin 8` (`dihedralCode`, bijective, with the pair exchange as the top
bit and product `dihedralCodeMul`) and the matched dihedral group by `Fin 32`
(`matchedDihedralCode`), using the common pair-exchange bit followed by the two pairs of local
flips. The numbering is bijective, sends `0` to the identity, and turns `matchedDihedralCodeMul`
into the group product (`matchedDihedralCode_mul`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv

namespace Erdos1162

namespace MatchedDihedralCoordinates

def dihedralCodePerm (c : Fin 8) : Perm (Fin 4) :=
  (if 4 ≤ c.val then swap 0 2 * swap 1 3 else 1) *
    ((if c.val.testBit 0 then swap 0 1 else 1) *
      (if c.val.testBit 1 then swap 2 3 else 1))

theorem dihedralCode_commute :
    ∀ c, dihedralCodePerm c * squareFlip = squareFlip * dihedralCodePerm c := by
  decide +kernel

def dihedralCode (c : Fin 8) : dihedralBlock :=
  ⟨dihedralCodePerm c, Subgroup.mem_centralizer_singleton_iff.mpr (dihedralCode_commute c)⟩

private theorem dihedralCode_injective : Function.Injective dihedralCode := by
  intro a b h
  exact (show ∀ a b : Fin 8, dihedralCodePerm a = dihedralCodePerm b → a = b by
    decide +kernel) a b (congrArg Subtype.val h)

private theorem dihedralCode_surjective : Function.Surjective dihedralCode := by
  let : Fintype dihedralBlock := Fintype.ofFinite _
  have hcard : Nat.card dihedralBlock = 8 := card_profileOrbitNormalizer 0
  have h : Fintype.card (Fin 8) = Fintype.card dihedralBlock := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]
  exact ((Fintype.bijective_iff_injective_and_card dihedralCode).mpr
    ⟨dihedralCode_injective, h⟩).2

theorem dihedralCode_exchange : ∀ a : Fin 8,
    (dihedralPairExchange (dihedralCode a)).toAdd.val = a.val / 4 := by
  decide +kernel

def dihedralCodeMul (a b : Fin 8) : Fin 8 :=
  let bits := a.val % 4
  let transported := if 4 ≤ b.val then 2 * (bits % 2) + bits / 2 else bits
  ⟨(4 * ((a.val / 4) ^^^ (b.val / 4)) + (transported ^^^ (b.val % 4))) % 8,
    Nat.mod_lt _ (by decide)⟩

private theorem dihedralCode_mul (a b : Fin 8) :
    dihedralCode (dihedralCodeMul a b) = dihedralCode a * dihedralCode b := by
  apply Subtype.ext
  exact (show ∀ a b : Fin 8,
    dihedralCodePerm (dihedralCodeMul a b) = dihedralCodePerm a * dihedralCodePerm b by
    decide +kernel) a b

def leftCode (c : Fin 32) : Fin 8 :=
  ⟨4 * (c.val / 16) + (c.val / 4) % 4, by have := c.isLt; omega⟩

def rightCode (c : Fin 32) : Fin 8 :=
  ⟨4 * (c.val / 16) + c.val % 4, by have := c.isLt; omega⟩

theorem codes_share_exchange (c : Fin 32) :
    (leftCode c).val / 4 = (rightCode c).val / 4 := by
  have := c.isLt
  change (4 * (c.val / 16) + (c.val / 4) % 4) / 4 =
    (4 * (c.val / 16) + c.val % 4) / 4
  omega

end MatchedDihedralCoordinates

open MatchedDihedralCoordinates

/-- Number the common pair-exchange bit, followed by the two pairs of local flips. -/
def matchedDihedralCode (c : Fin 32) : matchedDihedral :=
  ⟨(dihedralCode (leftCode c), dihedralCode (rightCode c)), by
    have h : (dihedralPairExchange (dihedralCode (leftCode c))).toAdd.val =
        (dihedralPairExchange (dihedralCode (rightCode c))).toAdd.val := by
      rw [dihedralCode_exchange (leftCode c), dihedralCode_exchange (rightCode c)]
      exact codes_share_exchange c
    exact congrArg Multiplicative.ofAdd ((ZMod.val_injective 2) h)⟩

theorem matchedDihedralCode_injective : Function.Injective matchedDihedralCode := by
  intro a b h
  have hl := dihedralCode_injective (congrArg (fun g : matchedDihedral => g.val.1) h)
  have hr := dihedralCode_injective (congrArg (fun g : matchedDihedral => g.val.2) h)
  exact (show ∀ a b : Fin 32,
    leftCode a = leftCode b → rightCode a = rightCode b → a = b by decide +kernel) a b hl hr

theorem matchedDihedralCode_surjective : Function.Surjective matchedDihedralCode := by
  intro g
  obtain ⟨a, ha⟩ := dihedralCode_surjective g.val.1
  obtain ⟨b, hb⟩ := dihedralCode_surjective g.val.2
  have hq : a.val / 4 = b.val / 4 := by
    rw [← dihedralCode_exchange, ← dihedralCode_exchange, ha, hb, (mem_matchedDihedral _).mp g.property]
  obtain ⟨c, hc₁, hc₂⟩ := (show ∀ a b : Fin 8, a.val / 4 = b.val / 4 →
    ∃ c : Fin 32, leftCode c = a ∧ rightCode c = b by decide +kernel) a b hq
  refine ⟨c, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change dihedralCode (leftCode c) = g.val.1
    simpa only [hc₁] using ha
  · change dihedralCode (rightCode c) = g.val.2
    simpa only [hc₂] using hb

theorem matchedDihedralCode_zero : matchedDihedralCode 0 = 1 := by
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext <;> decide +kernel

/-- Multiply the two dihedral components in the same compact numbering. -/
def matchedDihedralCodeMul (a b : Fin 32) : Fin 32 :=
  let c := dihedralCodeMul (leftCode a) (leftCode b)
  let d := dihedralCodeMul (rightCode a) (rightCode b)
  ⟨(16 * (c.val / 4) + 4 * (c.val % 4) + d.val % 4) % 32, Nat.mod_lt _ (by decide)⟩

theorem matchedDihedralCode_mul (a b : Fin 32) :
    matchedDihedralCode (matchedDihedralCodeMul a b) =
      matchedDihedralCode a * matchedDihedralCode b := by
  have hl := (show ∀ a b : Fin 32, leftCode (matchedDihedralCodeMul a b) =
    dihedralCodeMul (leftCode a) (leftCode b) by decide +kernel) a b
  have hr := (show ∀ a b : Fin 32, rightCode (matchedDihedralCodeMul a b) =
    dihedralCodeMul (rightCode a) (rightCode b) by decide +kernel) a b
  apply Subtype.ext
  apply Prod.ext
  · change dihedralCode (leftCode (matchedDihedralCodeMul a b)) = _
    rw [hl, dihedralCode_mul]
    rfl
  · change dihedralCode (rightCode (matchedDihedralCodeMul a b)) = _
    rw [hr, dihedralCode_mul]
    rfl

end Erdos1162
