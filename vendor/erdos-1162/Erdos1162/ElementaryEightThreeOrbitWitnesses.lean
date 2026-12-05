module

public import Erdos1162.ElementaryEightCarry
public import Erdos1162.ElementaryEightXorChart
import Mathlib.Data.Fin.VecNotation

/-!
# Three XOR translates outside the augmentation cube

Let `J²` and `J³` be the second and third augmentation layers of the binary functions on `BitVec 3`.
If `v ∉ J²`, there are three XOR translates of `v` whose sums in distinct pairs all lie outside `J³`
(`exists_three_xor_translates_outside_J3`). For `v ∈ J²`, the difference of `v` and any XOR
translate lies in `J³` (`delta_inJ3_of_inJ2`).
-/

public section

open scoped BigOperators

namespace Erdos1162.ElementaryEightCarry

private def orbitDirections (w : BitVec 3) : Fin 3 → BitVec 3 :=
  ![0, if w = 1 then 2 else 1, if w = 1 ∨ w = 2 ∨ w = 3 then 4 else 2]

private theorem orbitDirections_first : ∀ (w : BitVec 3) (i j : Fin 3),
    i ≠ j → ∃ p, coord (orbitDirections w i) p + coord (orbitDirections w j) p ≠ 0 := by
  decide +kernel

private theorem orbitDirections_second : ∀ (w : BitVec 3) (i j : Fin 3),
    w ≠ 0 → i ≠ j → ∃ p q,
      (coord (orbitDirections w i) p + coord (orbitDirections w j) p) * coord w q +
      (coord (orbitDirections w i) q + coord (orbitDirections w j) q) * coord w p ≠ 0 := by
  decide +kernel

private theorem coord_elementaryEightWord : ∀ (m : Fin 3 → ZMod 2) i,
    coord (elementaryEightWord m) i = m i := by
  decide +kernel

private theorem coord_zero : ∀ i, coord 0 i = 0 := by decide +kernel

/-- A binary moment vector splits the three selected directions into distinct
cosets modulo the augmentation cube whenever the pair-sum is outside the
augmentation square. -/
theorem exists_three_xor_translates_outside_J3 (v : Vector) (hv : ¬ inJ2 v) :
    ∃ s : Fin 3 → BitVec 3, ∀ i j, i ≠ j →
      ¬ inJ3 (fun x => v (s i ^^^ x) + v (s j ^^^ x)) := by
  let w := elementaryEightWord (first v)
  let s := orbitDirections w
  have hc (i : Fin 3) : coord w i = first v i := coord_elementaryEightWord _ _
  refine ⟨s, fun i j hij hJ => ?_⟩
  have hdelta : (fun x => v (s i ^^^ x) + v (s j ^^^ x)) = delta (s i) v + delta (s j) v := by
    funext x
    change v (s i ^^^ x) + v (s j ^^^ x) = (v (s i ^^^ x) + v x) + (v (s j ^^^ x) + v x)
    rw [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
  rw [hdelta] at hJ
  rcases (show ∀ p : ZMod 2, p = 0 ∨ p = 1 by decide +kernel) (parity v) with hp | hp
  · have hw : w ≠ 0 := by
      intro h
      apply hv
      refine ⟨hp,fun k => ?_⟩
      rw [← hc,h,coord_zero]
    obtain ⟨p,q,hpq⟩ := orbitDirections_second w i j hw hij
    apply hpq
    rw [hc p,hc q]
    have hm := hJ.2 p q
    simp only [second_add,second_delta,hp,mul_zero,add_zero] at hm
    change (coord (s i) p + coord (s j) p) * first v q +
      (coord (s i) q + coord (s j) q) * first v p = 0
    rw [add_mul,add_mul,add_add_add_comm]
    exact hm
  · obtain ⟨p,hp'⟩ := orbitDirections_first w i j hij
    apply hp'
    simpa only [first_add,first_delta,hp,mul_one] using hJ.1.2 p

/-- A single displacement of a vector in J² lies in J³. -/
theorem delta_inJ3_of_inJ2 (a : BitVec 3) {v : Vector} (hv : inJ2 v) : inJ3 (delta a v) := by
  obtain ⟨hp,hf⟩ := hv
  change parity v = 0 at hp
  refine ⟨⟨parity_delta _ _,fun i => ?_⟩,fun i j => ?_⟩
  · rw [first_delta,hp,mul_zero]
  · simp only [second_delta,hf,hp,mul_zero,add_zero]

/-- info: 'Erdos1162.ElementaryEightCarry.exists_three_xor_translates_outside_J3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_three_xor_translates_outside_J3

end Erdos1162.ElementaryEightCarry
