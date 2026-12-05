module

public import Mathlib.GroupTheory.RegularWreathProduct
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum

/-!
# The binary-tree Sylow subgroup of S_8

The iterated wreath product `W` of three copies of `C₂` acts faithfully on eight leaves labelled by
binary digits (`action_injective`). Its 128 elements are encoded as switch words in `Fin 128`, one
switch per internal vertex of the binary tree, with an explicit bit formula `bitAction` and a
decoder giving `wordEquiv : Fin 128 ≃ W`. The image of `W` is a Sylow `2`-subgroup of `S_8`
(`sylow`).
-/

@[expose] public section

open Equiv

namespace Erdos1162.TreeSylowEight

abbrev Bit := Multiplicative (ZMod 2)
abbrev W := IteratedWreathProduct Bit 3

def readBit (x i : ℕ) : ℕ := (x.testBit i).toNat

theorem readBit_le_one (x i : ℕ) : readBit x i ≤ 1 := by
  unfold readBit
  cases x.testBit i <;> decide

def bit (x i : ℕ) : Bit := Multiplicative.ofAdd (readBit x i : ZMod 2)

def unsigned (x : Bit) : ℕ := x.toAdd.val

theorem unsigned_le_one (x : Bit) : unsigned x ≤ 1 := by
  have h := ZMod.val_lt x.toAdd
  unfold unsigned
  omega

def number (x : Fin 3 → Bit) : Fin 8 :=
  ⟨unsigned (x 0)+2*unsigned (x 1)+4*unsigned (x 2),by
    have h₀ := unsigned_le_one (x 0)
    have h₁ := unsigned_le_one (x 1)
    have h₂ := unsigned_le_one (x 2)
    omega⟩

def digits (x : Fin 8) : Fin 3 → Bit := ![bit x.val 0,bit x.val 1,bit x.val 2]

theorem digits_number : ∀ x, digits (number x) = x := by decide +kernel
theorem number_digits : ∀ x, number (digits x) = x := by decide +kernel

def labels : (Fin 3 → Bit) ≃ Fin 8 := ⟨number,digits,digits_number,number_digits⟩

/-- The compact word records one switch per internal binary-tree vertex,
at its input prefix in breadth-first order. -/
def word (x : Fin 128) : W :=
  let root := bit x.val 0
  ⟨fun a =>
    let p := a*root⁻¹
    let top := bit x.val (1+unsigned p)
    ⟨fun b =>
      let q := b*top⁻¹
      ⟨fun _ => PUnit.unit,bit x.val (3+2*unsigned p+unsigned q)⟩,top⟩,root⟩

def action : W →* Perm (Fin 8) :=
  labels.permCongrHom.toMonoidHom.comp (iteratedWreathToPermHom Bit 3)

theorem action_injective : Function.Injective action :=
  labels.permCongrHom.injective.comp (iteratedWreathToPermHomInj Bit 3)

/-- The explicit bit formula used by the finite table generator. -/
def bitAction (w : Fin 128) (x : Fin 8) : Fin 8 :=
  let a := (x.val.testBit 2 != w.val.testBit 0).toNat
  let b := (x.val.testBit 1 != w.val.testBit (1+readBit x.val 2)).toNat
  let c := (x.val.testBit 0 != w.val.testBit (3+x.val/2)).toNat
  ⟨4*a+2*b+c,by
    have h (t : Bool) : t.toNat ≤ 1 := by cases t <;> decide
    have ha := h (x.val.testBit 2 != w.val.testBit 0)
    have hb := h (x.val.testBit 1 != w.val.testBit (1+readBit x.val 2))
    have hc := h (x.val.testBit 0 != w.val.testBit (3+x.val/2))
    omega⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem action_word_eq_bitAction : ∀ (w : Fin 128) (x : Fin 8), action (word w) x = bitAction w x := by
  decide +kernel

/-- Read each switch at the first input leaf below its node. -/
def decode (f : Fin 8 → Fin 8) : Fin 128 :=
  ⟨readBit (f 0).val 2 + 2*readBit (f 0).val 1 + 4*readBit (f 4).val 1 +
      8*readBit (f 0).val 0 + 16*readBit (f 2).val 0 +
      32*readBit (f 4).val 0 + 64*readBit (f 6).val 0,by
    have h₀ := readBit_le_one (f 0).val 2
    have h₁ := readBit_le_one (f 0).val 1
    have h₂ := readBit_le_one (f 4).val 1
    have h₃ := readBit_le_one (f 0).val 0
    have h₄ := readBit_le_one (f 2).val 0
    have h₅ := readBit_le_one (f 4).val 0
    have h₆ := readBit_le_one (f 6).val 0
    omega⟩

theorem decode_bits : ∀ w : Fin 128, decode (bitAction w) = w := by
  decide +kernel

theorem decode_word (w : Fin 128) : decode (action (word w)) = w := by
  change decode (fun x => action (word w) x) = w
  rw [show (fun x => action (word w) x) = bitAction w from funext (action_word_eq_bitAction w)]
  exact decode_bits w

theorem card_wreath : Nat.card W = 128 := by
  have h : Nat.card Bit = 2 := by
    change Nat.card (ZMod 2) = 2
    simp
  rw [IteratedWreathProduct.card,h]
  decide +kernel

/-- This equivalence gives a computable index for every element of the actual wreath group. -/
def wordEquiv : Fin 128 ≃ W where
  toFun := word
  invFun g := decode (action g)
  left_inv := decode_word
  right_inv g := by
    have hi : Function.Injective word :=
      (show Function.LeftInverse (fun g => decode (action g)) word from decode_word).injective
    have hs : Function.Surjective word := ((Nat.bijective_iff_injective_and_card word).2
      ⟨hi,by rw [Nat.card_fin,card_wreath]⟩).2
    obtain ⟨w,rfl⟩ := hs g
    change word (decode (action (word w))) = word w
    rw [decode_word]

/-- The image of the depth-three binary-tree action is a literal Sylow subgroup of S₈. -/
def sylow : letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; Sylow 2 (Perm (Fin 8)) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply Sylow.ofCard action.range
  rw [← Nat.card_congr (MonoidHom.ofInjective action_injective).toEquiv,card_wreath,
    Nat.card_perm,Nat.card_fin]
  decide +kernel

/-- info: 'Erdos1162.TreeSylowEight.wordEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wordEquiv

end Erdos1162.TreeSylowEight
