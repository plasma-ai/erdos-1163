module

public import Erdos1162.OrbitKernelCharacters
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Algebra.Field.ZMod

/-!
# Even-permutation-invariant subgroups of four-pair sign patterns

Defines `FourPairSigns`, the sign patterns `Fin 4 → ZMod 2` on four pairs written multiplicatively.
`exists_character_cutting_out` shows that every subgroup of sign patterns stable under even
permutations of the pairs is the largest such stable subgroup inside the kernel of a single
character, proved through explicit cases on the parity and front characters.
-/

@[expose] public section

open Equiv

namespace Erdos1162

/-- Sign patterns on four pairs, written multiplicatively. -/
abbrev FourPairSigns := Fin 4 → Multiplicative (ZMod 2)

namespace FourPairSigns

/-- The pattern that flips every pair. -/
private def allFlip : FourPairSigns := fun _ => Multiplicative.ofAdd 1

/-- The pattern that flips only the first pair. -/
private def firstFlip : FourPairSigns := Pi.mulSingle 0 (Multiplicative.ofAdd 1)

/-- The pattern that flips the first two pairs. -/
private def frontFlip : FourPairSigns :=
  fun i => if i.val < 2 then Multiplicative.ofAdd 1 else 1

/-- The product of all four signs. -/
private def parity : FourPairSigns →* Multiplicative (ZMod 2) where
  toFun v := v 0 * v 1 * v 2 * v 3
  map_one' := by simp
  map_mul' v w := by
    simp only [Pi.mul_apply]
    ac_rfl

/-- The product of the first two signs. -/
private def frontChar : FourPairSigns →* Multiplicative (ZMod 2) :=
  Pi.evalMonoidHom (fun _ : Fin 4 => Multiplicative (ZMod 2)) 0 *
    Pi.evalMonoidHom (fun _ : Fin 4 => Multiplicative (ZMod 2)) 1

private theorem sign_cases :
    ∀ c : Multiplicative (ZMod 2), c = 1 ∨ c = Multiplicative.ofAdd 1 := by
  decide

/-- Three even translates of an odd pattern multiply to `firstFlip`. -/
private theorem odd_translates_mul_eq_firstFlip : ∀ v : FourPairSigns, parity v ≠ 1 →
    ∃ a : Perm (Fin 4), a.sign = 1 ∧ ∃ b : Perm (Fin 4), b.sign = 1 ∧
      ∃ c : Perm (Fin 4), c.sign = 1 ∧ (v ∘ a) * (v ∘ b) * (v ∘ c) = firstFlip := by
  decide +kernel

/-- Even permutations move `firstFlip` to every single flip. -/
private theorem firstFlip_translate_eq_mulSingle : ∀ i : Fin 4,
    ∃ p : Perm (Fin 4), p.sign = 1 ∧
      firstFlip ∘ p = Pi.mulSingle i (Multiplicative.ofAdd 1) := by
  decide +kernel

/-- An even pattern other than `1` and `allFlip` has an even translate equal to `frontFlip`. -/
private theorem even_translate_eq_frontFlip : ∀ v : FourPairSigns, parity v = 1 → v ≠ 1 →
    v ≠ allFlip → ∃ p : Perm (Fin 4), p.sign = 1 ∧ v ∘ p = frontFlip := by
  decide +kernel

/-- Every even pattern is a product of two even translates of `frontFlip`. -/
private theorem even_eq_mul_frontFlip_translates : ∀ w : FourPairSigns, parity w = 1 →
    ∃ a : Perm (Fin 4), a.sign = 1 ∧ ∃ b : Perm (Fin 4), b.sign = 1 ∧
      w = (frontFlip ∘ a) * (frontFlip ∘ b) := by
  decide +kernel

/-- Only `1` and `allFlip` lie in every even translate of the kernel of `frontChar`. -/
private theorem frontChar_cut : ∀ w : FourPairSigns,
    (∀ p : Perm (Fin 4), p.sign = 1 → frontChar (w ∘ p) = 1) → w = 1 ∨ w = allFlip := by
  decide +kernel

/-- Only `1` lies in every even translate of the kernel of the first sign. -/
private theorem firstSign_cut : ∀ w : FourPairSigns,
    (∀ p : Perm (Fin 4), p.sign = 1 →
      Pi.evalMonoidHom (fun _ : Fin 4 => Multiplicative (ZMod 2)) 0 (w ∘ p) = 1) → w = 1 := by
  decide +kernel

/-- Every subgroup of sign patterns that is stable under even permutations of the pairs is the
largest stable subgroup inside the kernel of a single character. -/
theorem exists_character_cutting_out (K : Subgroup FourPairSigns)
    (hK : ∀ v ∈ K, ∀ p : Perm (Fin 4), p.sign = 1 → v ∘ p ∈ K) :
    ∃ χ : FourPairSigns →* Multiplicative (ZMod 2), K ≤ χ.ker ∧
      ∀ w : FourPairSigns, (∀ p : Perm (Fin 4), p.sign = 1 → χ (w ∘ p) = 1) → w ∈ K := by
  by_cases hodd : ∃ v ∈ K, parity v ≠ 1
  · -- An odd pattern forces every pattern into `K`.
    obtain ⟨v, hv, hpar⟩ := hodd
    obtain ⟨a, ha, b, hb, c, hc, habc⟩ := odd_translates_mul_eq_firstFlip v hpar
    have hfirst : firstFlip ∈ K :=
      habc ▸ K.mul_mem (K.mul_mem (hK v hv a ha) (hK v hv b hb)) (hK v hv c hc)
    have hall : ∀ w, w ∈ K := by
      intro w
      rw [← Finset.univ_prod_mulSingle w]
      refine K.prod_mem fun i _ => ?_
      rcases sign_cases (w i) with h | h
      · rw [h, Pi.mulSingle_one]
        exact K.one_mem
      · obtain ⟨p, hp, hpe⟩ := firstFlip_translate_eq_mulSingle i
        rw [h, ← hpe]
        exact hK _ hfirst p hp
    exact ⟨1, fun v _ => MonoidHom.mem_ker.mpr rfl, fun w _ => hall w⟩
  push Not at hodd
  by_cases hmid : ∃ v ∈ K, v ≠ 1 ∧ v ≠ allFlip
  · -- `K` is the subgroup of even patterns.
    obtain ⟨v, hv, hv1, hvall⟩ := hmid
    obtain ⟨a, ha, hva⟩ := even_translate_eq_frontFlip v (hodd v hv) hv1 hvall
    have hfront : frontFlip ∈ K := hva ▸ hK v hv a ha
    refine ⟨parity, fun u hu => hodd u hu, fun w hw => ?_⟩
    obtain ⟨b, hb, c, hc, hbc⟩ := even_eq_mul_frontFlip_translates w (hw 1 (Perm.sign_one))
    rw [hbc]
    exact K.mul_mem (hK _ hfront b hb) (hK _ hfront c hc)
  push Not at hmid
  by_cases hflip : allFlip ∈ K
  · -- `K` is `{1, allFlip}`.
    refine ⟨frontChar, fun u hu => ?_, fun w hw => ?_⟩
    · by_cases hu1 : u = 1
      · rw [hu1]
        exact one_mem _
      · rw [hmid u hu hu1]
        exact MonoidHom.mem_ker.mpr (by decide)
    · rcases frontChar_cut w hw with h | h
      · rw [h]
        exact K.one_mem
      · rw [h]
        exact hflip
  · -- `K` is trivial.
    refine ⟨Pi.evalMonoidHom (fun _ : Fin 4 => Multiplicative (ZMod 2)) 0, fun u hu => ?_,
      fun w hw => ?_⟩
    · by_cases hu1 : u = 1
      · rw [hu1]
        exact one_mem _
      · exact absurd (hmid u hu hu1 ▸ hu) hflip
    · rw [firstSign_cut w hw]
      exact K.one_mem

end FourPairSigns
end Erdos1162
