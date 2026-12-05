module

public import Erdos1162.ElementaryEightCarry

/-!
# Orientation of offsets on eight regular labels

Write `Δ_s v = v(s ⊕ ·) + v` for the translation difference on binary functions on `BitVec 3`, and
let `J²` and `J³` be the second and third augmentation layers. For three distinct nonzero directions
`s i`, suppose each `Δ_(s i) (v i)` and each pairwise mixed residue `Δ_(s j) (v i) + Δ_(s i) (v j)`
lies in `J³`. Then a single binary function `a` satisfies `v i + Δ_(s i) a ∈ J²` for all three
indices (`exists_offset_orientation`).
-/

public section

open scoped BigOperators

namespace Erdos1162.ElementaryEightCarry

private theorem direction_pivot : ∀ s : BitVec 3, s ≠ 0 → ∃ i, coord s i = 1 := by
  decide +kernel

private theorem direction_pair_pivot : ∀ s t : BitVec 3,
    s ≠ 0 → t ≠ 0 → s ≠ t → ∃ i j, coord s i * coord t j + coord s j * coord t i = 1 := by
  decide +kernel

private theorem eq_of_add_eq_zero_binary : ∀ x y : ZMod 2, x+y = 0 → x = y := by
  decide +kernel

private theorem add_self_eq_zero_binary : ∀ x : ZMod 2, x+x = 0 := by
  decide +kernel

private theorem parity_add (v w : Vector) : parity (v+w) = parity v + parity w := by
  simp [parity, Finset.sum_add_distrib]

private theorem parity_supported_at_zero (k : ZMod 2) :
    parity (fun x => if x = 0 then k else 0) = k := by
  simp [parity]

/-- The square constraints force each offset's parity to vanish and its first
moment vector to be a scalar multiple of the XOR direction. -/
private theorem offset_scalar_of_square (s : BitVec 3) (hs : s ≠ 0) (v : Vector)
    (h : inJ3 (delta s v)) : parity v = 0 ∧ ∃ k : ZMod 2, ∀ i, first v i = k * coord s i := by
  obtain ⟨b,hb⟩ := direction_pivot s hs
  have hp : parity v = 0 := by
    simpa only [first_delta,hb,one_mul] using h.1.2 b
  refine ⟨hp,first v b,fun i => ?_⟩
  have he : first v i + coord s i * first v b = 0 := by
    simpa only [second_delta,hb,hp,one_mul,mul_zero,add_zero] using h.2 b i
  exact (eq_of_add_eq_zero_binary _ _ he).trans (mul_comm _ _)

/-- One orientation vector removes all three offsets modulo the square of the
augmentation ideal. The mixed relations identify the three scalar first moments. -/
theorem exists_offset_orientation (s : Fin 3 → BitVec 3) (v : Fin 3 → Vector)
    (hs : ∀ i, s i ≠ 0) (hinj : Function.Injective s)
    (hsquare : ∀ i, inJ3 (delta (s i) (v i)))
    (hmixed : ∀ i j, i ≠ j → inJ3 (delta (s j) (v i) + delta (s i) (v j))) :
    ∃ a : Vector, ∀ i, inJ2 (v i + delta (s i) a) := by
  have hpar (i : Fin 3) : parity (v i) = 0 :=
    (offset_scalar_of_square (s i) (hs i) (v i) (hsquare i)).1
  choose k hk using fun i => (offset_scalar_of_square (s i) (hs i) (v i) (hsquare i)).2
  have hcommon (i : Fin 3) : k i = k 0 := by
    by_cases hi : i = 0
    · rw [hi]
    obtain ⟨p,q,hpq⟩ := direction_pair_pivot (s i) (s 0) (hs i) (hs 0) (fun h => hi (hinj h))
    have hm :
        (coord (s 0) p * (k i * coord (s i) q) + coord (s 0) q * (k i * coord (s i) p)) +
        (coord (s i) p * (k 0 * coord (s 0) q) + coord (s i) q * (k 0 * coord (s 0) p)) = 0 := by
      simpa only [second_add,second_delta,hpar,hk,mul_zero,add_zero] using (hmixed i 0 hi).2 p q
    apply eq_of_add_eq_zero_binary
    calc
      k i + k 0 = (k i + k 0) * (coord (s i) p * coord (s 0) q + coord (s i) q * coord (s 0) p) := by
        rw [hpq,mul_one]
      _ = _ := by
        convert hm using 1
        ring
  let a : Vector := fun x => if x = 0 then k 0 else 0
  have hpa : parity a = k 0 := parity_supported_at_zero (k 0)
  refine ⟨a,fun i => ⟨?_,fun j => ?_⟩⟩
  · change parity (v i + delta (s i) a) = 0
    rw [parity_add,hpar,parity_delta,add_zero]
  · rw [first_add,first_delta,hpa,hk,hcommon,mul_comm (k 0)]
    exact add_self_eq_zero_binary _

/-- info: 'Erdos1162.ElementaryEightCarry.exists_offset_orientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_offset_orientation

end Erdos1162.ElementaryEightCarry
