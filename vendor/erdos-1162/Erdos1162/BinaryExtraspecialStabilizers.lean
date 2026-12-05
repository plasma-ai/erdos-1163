module

public import Erdos1162.ExtraspecialEightCensus
public import Erdos1162.TreeSylowOperations
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Word tests for stabilizers in the extraspecial block

The bijection `vector` decodes eight-bit words as binary functions on eight points. The operation
`actWord` implements pullback, and `actionWords` lists the tree words acting in `finBlock`. If the
difference between a vector and each of its pullbacks by a subgroup of `finBlock` belongs to a set
encoded by `inMask`, the subgroup order is at most the length of the corresponding list
`fixingWords` (`card_le_fixingWords_length`).
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.ExtraspecialBinaryModule

open ExtraspecialBlock

/-- Read the eight coordinates of a binary vector. -/
def vector (a : BitVec 8) (i : Fin 8) : ZMod 2 :=
  if a.getLsbD i.val then 1 else 0

theorem vector_injective : Function.Injective vector := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have he := congrFun h ⟨i,hi⟩
  change (if a.getLsbD i then 1 else 0 : ZMod 2) =
    (if b.getLsbD i then 1 else 0 : ZMod 2) at he
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all

@[simp] theorem vector_zero : vector 0 = 0 := by
  funext i
  simp [vector]

@[simp] theorem vector_xor (a b : BitVec 8) : vector (a ^^^ b) = vector a + vector b := by
  funext i
  change (if (a ^^^ b).getLsbD i then 1 else 0 : ZMod 2) =
    (if a.getLsbD i then 1 else 0) + (if b.getLsbD i then 1 else 0)
  rw [BitVec.getLsbD_xor]
  cases a.getLsbD i.val <;> cases b.getLsbD i.val <;> decide +kernel

def fromBits (a : Fin 8 → Bool) : BitVec 8 :=
  (BitVec.ofBoolListLE (List.ofFn a)).cast (by simp)

private theorem getLsbD_fromBits (a : Fin 8 → Bool) (i : Fin 8) :
    (fromBits a).getLsbD i.val = a i := by
  simp only [fromBits,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD,List.getElem?_ofFn,i.isLt,dite_eq_left,Option.getD_some]

theorem vector_surjective : Function.Surjective vector := by
  intro v
  use fromBits fun i => decide (v i = 1)
  funext i
  rw [vector,getLsbD_fromBits]
  exact (show ∀ x : ZMod 2, (if decide (x = 1) then 1 else 0) = x by decide +kernel) (v i)

/-- Pull back a binary vector by the tree word's permutation. -/
def actWord (w : Fin 128) (a : BitVec 8) : BitVec 8 :=
  fromBits fun i => a.getLsbD (TreeSylowEight.bitAction w i).val

theorem vector_actWord (w : Fin 128) (a : BitVec 8) (i : Fin 8) :
    vector (actWord w a) i = vector a (TreeSylowEight.action (TreeSylowEight.word w) i) := by
  simp only [vector,actWord,getLsbD_fromBits,TreeSylowEight.action_word_eq_bitAction]

/-- The words acting as the concrete extraspecial permutation group. -/
def actionWords : List (Fin 128) :=
  (List.finRange 128).filter fun w => blockWordMask.testBit w.val

theorem mem_actionWords (w : Fin 128) :
    w ∈ actionWords ↔ TreeSylowEight.action (TreeSylowEight.word w) ∈ finBlock := by
  simp only [actionWords,List.mem_filter,List.mem_finRange,true_and]
  constructor
  · intro hw
    exact mem_finBlock_iff_exists_masked_word.mpr ⟨w,hw,rfl⟩
  · intro hw
    obtain ⟨u,hu,he⟩ := mem_finBlock_iff_exists_masked_word.mp hw
    have hwu := TreeSylowEight.wordEquiv.injective (TreeSylowEight.action_injective he)
    exact hwu ▸ hu

/-- The Boolean membership function of a set of encoded binary vectors. -/
def inMask (m : BitVec 256) (a : BitVec 8) : Bool := m.getLsbD a.toNat

/-- The words fixing a vector modulo the given subspace. -/
def fixingWords (m : BitVec 256) (a : BitVec 8) : List (Fin 128) :=
  actionWords.filter fun w => inMask m (actWord w a ^^^ a)

private theorem card_subtype_mem_list_le {α : Type*} [DecidableEq α] (l : List α) :
    Nat.card {a : α // a ∈ l} ≤ l.length := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun _ => List.mem_toFinset.symm))]
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact List.toFinset_card_le l

/-- A subgroup fixing the vector modulo the given subspace injects into the word test. -/
theorem card_le_fixingWords_length (H : Subgroup (Equiv.Perm (Fin 8))) (hH : H ≤ finBlock)
    (R : Set (Fin 8 → ZMod 2)) (m : BitVec 256) (a : BitVec 8)
    (hm : ∀ b : BitVec 8, vector b ∈ R ↔ inMask m b = true)
    (hfix : ∀ g : H, (fun i => vector a (g.val i) + vector a i) ∈ R) :
    Nat.card H ≤ (fixingWords m a).length := by
  classical
  have he (g : H) := mem_finBlock_iff_exists_masked_word.mp (hH g.property)
  let f (g : H) : {w : Fin 128 // w ∈ fixingWords m a} := by
    refine ⟨(he g).choose,?_⟩
    have hw := (he g).choose_spec
    apply List.mem_filter.mpr
    refine ⟨(mem_actionWords _).mpr (hw.2 ▸ hH g.property),hm _ |>.mp ?_⟩
    convert hfix g using 1
    funext i
    rw [vector_xor,Pi.add_apply,vector_actWord,← hw.2]
  refine (Nat.card_le_card_of_injective f ?_).trans (card_subtype_mem_list_le _)
  intro g h hgh
  apply Subtype.ext
  have hw : (he g).choose = (he h).choose := congrArg Subtype.val hgh
  rw [(he g).choose_spec.2,(he h).choose_spec.2,hw]

end Erdos1162.ExtraspecialBinaryModule
