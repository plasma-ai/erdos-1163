module

public import Erdos1162.InducedPrimarySylow
import all Erdos1162.InducedPrimarySylow

/-!
# Generation bounds for induced modules at index divisible by p

Let `H ≤ G` with `G` finite, and let `V` be a finite-dimensional `ZMod p` representation of `H` for
prime `p`. If `a ≤ v_p([G:H])` and `D·middleLevelNumber p j ≤ N·p^j` for every `j ≥ a`,
`induced_primary_sylow_uniform_with_width` gives a common generator bound `B` for all
subrepresentations of the induced representation with `D·B ≤ N·dim V·[G:H]`. When `p` divides
`[G:H]`, `induced_primary_sylow_uniform_of_dvd` gives such a bound with `p·B ≤ dim V·[G:H]`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1162

/-- The trailing coordinates determine a point in a fixed-rank layer. -/
theorem primeGridMiddleWidth_le_tail (p j : ℕ) : Grid.middleLevelNumber p (j+1) ≤ p^j := by
  classical
  let S := (Finset.univ.filter (fun x : Grid p (j+1) =>
    Grid.digitSum x = ((j+1)*(p-1))/2))
  let tail (x : ↥S) : Grid p j := Fin.tail x.val
  have hi : Function.Injective tail := by
    intro x y h
    change Fin.tail x.val = Fin.tail y.val at h
    have hx := (Finset.mem_filter.mp x.property).2
    have hy := (Finset.mem_filter.mp y.property).2
    rw [Grid.digitSum_eq_add_digitSum_tail] at hx hy
    rw [h] at hx
    have h0 : x.val 0 = y.val 0 := Fin.ext (Nat.add_right_cancel (hx.trans hy.symm))
    apply Subtype.ext
    rw [← Fin.cons_self_tail x.val, ← Fin.cons_self_tail y.val, h0, h]
  change S.card ≤ p^j
  rw [← Fintype.card_coe, ← Grid.card p j]
  exact Fintype.card_le_of_injective tail hi

set_option maxHeartbeats 400000 in
/-- A width bound for the prime grids controls every subrepresentation of the
induced action, by adding the bounds for the actual Sylow double cosets. -/
theorem induced_primary_sylow_uniform_with_width {p : ℕ} [Fact p.Prime]
    {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] (H : Subgroup G) (ρ : Representation (ZMod p) H V)
    {a numerator denominator : ℕ} (hVal : a ≤ H.index.factorization p)
    (hWidth : ∀ j, a ≤ j → denominator * Grid.middleLevelNumber p j ≤ numerator * p^j) :
    ∃ B : ℕ, SubrepresentationsGeneratedByAtMost (Representation.ind H.subtype ρ) B ∧
      denominator * B ≤ numerator * (Module.finrank (ZMod p) V * H.index) := by
  classical
  let S : Sylow p G := Classical.choice inferInstance
  let P : Subgroup G := S
  let O := DoubleCoset.Quotient (H : Set G) (P : Set G)
  let : Finite O := finite_doubleCoset_quotient H P
  let : Fintype O := Fintype.ofFinite _
  choose j hj hv using fun q : O => exists_index_intersectionSubgroup_eq_pow S H q.out
  let d := Module.finrank (ZMod p) V
  let c (q : O) := d * Grid.middleLevelNumber p (j q)
  refine ⟨∑ q : O,c q,?_ ,?_⟩
  · have hC := uniformBound_coind_of_mackey_widths P S.isPGroup' H ρ j hj
    let E := Rep.indCoindIso (Rep.of ρ)
    exact hC.of_surjective_intertwining E.inv.hom (Rep.epi_iff_surjective E.inv |>.mp inferInstance)
  · have hSum : (∑ q : O,p^(j q)) = H.index := by
      calc
        _ = ∑ q : O,(intersectionSubgroup H P q.out).index := Finset.sum_congr rfl fun q _ => (hj q).symm
        _ = _ := sum_index_intersectionSubgroup H P (x := fun q => q.out)
          (fun q => DoubleCoset.out_eq' q)
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ q : O,d*(numerator*p^(j q)) := by
        apply Finset.sum_le_sum
        intro q _
        dsimp only [c]
        rw [mul_left_comm denominator d]
        exact Nat.mul_le_mul_left _ (hWidth _ (hVal.trans (hv q)))
      _ = _ := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, hSum]
        dsimp only [d]
        ac_rfl

/-- Divisibility by the field characteristic saves one factor of that prime
in the generation bound for every subrepresentation of the induced module. -/
theorem induced_primary_sylow_uniform_of_dvd {p : ℕ} [Fact p.Prime]
    {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] (H : Subgroup G) (ρ : Representation (ZMod p) H V)
    (hdiv : p ∣ H.index) :
    ∃ B : ℕ, SubrepresentationsGeneratedByAtMost (Representation.ind H.subtype ρ) B ∧
      p * B ≤ Module.finrank (ZMod p) V * H.index := by
  have hp : p.Prime := Fact.out
  have hVal : 1 ≤ H.index.factorization p := (hp.pow_dvd_iff_le_factorization H.index_ne_zero_of_finite).mp
    (by simpa only [pow_one] using hdiv)
  obtain ⟨B,hB,hcount⟩ := induced_primary_sylow_uniform_with_width H ρ hVal
    (numerator := 1) (denominator := p) (fun j hj => by
      cases j with
      | zero => omega
      | succ k =>
        rw [one_mul,pow_succ,mul_comm (p^k) p]
        exact Nat.mul_le_mul_left _ (primeGridMiddleWidth_le_tail p k))
  exact ⟨B,hB,by simpa only [one_mul] using hcount⟩

/-- info: 'Erdos1162.induced_primary_sylow_uniform_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms induced_primary_sylow_uniform_of_dvd

end Erdos1162
