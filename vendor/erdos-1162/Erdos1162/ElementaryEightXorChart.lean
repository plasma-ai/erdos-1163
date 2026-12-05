module

public import Erdos1162.ElementaryBinaryActionChart
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

/-!
# XOR chart for elementary eight-point actions

Converts additively between `(ℤ/2)³` and three-bit words (`elementaryEightWordEquiv`). A faithful
transitive action of a finite group of exponent two on eight points becomes, after one relabelling
`e : X ≃ BitVec 3`, the regular XOR action `e(g • x) = c(g) ⊕ e(x)` for a surjective `c`
(`elementaryEight_xor_chart`).
-/

@[expose] public section

open MulAction

namespace Erdos1162

/-- The three coordinate values of a binary vector, recorded as bits. -/
def elementaryEightWord (v : Fin 3 → ZMod 2) : BitVec 3 :=
  BitVec.ofNat 3 ((v 0).val + 2 * (v 1).val + 4 * (v 2).val)

def elementaryEightVector (b : BitVec 3) : Fin 3 → ZMod 2 :=
  fun i => (b.getLsbD i.val).toNat

theorem elementaryEightVector_word : ∀ v, elementaryEightVector (elementaryEightWord v) = v := by
  decide +kernel

theorem elementaryEightWord_vector : ∀ b, elementaryEightWord (elementaryEightVector b) = b := by
  decide +kernel

theorem elementaryEightWord_add : ∀ v w : Fin 3 → ZMod 2,
    elementaryEightWord (v+w) = elementaryEightWord v ^^^ elementaryEightWord w := by
  decide +kernel

def elementaryEightWordEquiv : (Fin 3 → ZMod 2) ≃ BitVec 3 :=
  ⟨elementaryEightWord,elementaryEightVector,elementaryEightVector_word,elementaryEightWord_vector⟩

/-- An actual faithful elementary eight-point action is the regular action by
xor on three-bit labels after a single reindexing of the original points. -/
theorem elementaryEight_xor_chart
    {G X : Type} [Group G] [Finite G] [MulAction G X] [FaithfulSMul G X]
    [IsPretransitive G X] (x₀ : X) (hcard : Nat.card X = 8) (hsq : ∀ g : G, g^2 = 1) :
    ∃ (e : X ≃ BitVec 3) (c : G → BitVec 3), Function.Surjective c ∧
      ∀ g x, e (g • x) = c g ^^^ e x := by
  obtain ⟨e,c,h⟩ := elementaryBinary_action_chart x₀ 3 hcard hsq
  refine ⟨e.trans elementaryEightWordEquiv,fun g => elementaryEightWord (c g).toAdd,?_,?_⟩
  · intro b
    obtain ⟨g,hg⟩ := c.surjective (Multiplicative.ofAdd (elementaryEightVector b))
    refine ⟨g,?_⟩
    change elementaryEightWord (c g).toAdd = b
    rw [hg]
    exact elementaryEightWord_vector b
  · intro g x
    change elementaryEightWord (e (g • x)) = elementaryEightWord (c g).toAdd ^^^ elementaryEightWord (e x)
    rw [h,elementaryEightWord_add]

/-- info: 'Erdos1162.elementaryEight_xor_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms elementaryEight_xor_chart

end Erdos1162
