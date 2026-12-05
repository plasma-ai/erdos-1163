module

public import Erdos1162.BoundedElementaryCompressionCapacities
public import Erdos1162.BoundedWreathOrbitComparison
public import Erdos1162.ElementaryConjugationDualCount
import Mathlib.Tactic.Positivity

/-!
# Commutative wreath orbit step from induced generation

Assuming `BoundedInducedUniformGeneration`, `bounded_commutative_wreath_orbit_step_of_induced`
bounds the increase in orbit quotient map count at a commutative minimal normal layer. For each
local order bound `B` and integer `m > 0`, some `M > 0` works for all sufficiently large transitive
top degrees `s`. For a wreath embedding surjective on the top and on block stabilizers with
compressed image of rank at most `s/M`, the count for any exterior of degree `b` is at most
`2^⌊s(s+b)/m⌋` times the compressed count.
-/

public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped IsMulCommutative

namespace Erdos1162

open WreathProduct

/-- On the actual elementary compression kernel, uniform sublinear
generation controls every invariant quotient and fits the lift budget. -/
theorem bounded_commutative_wreath_orbit_step_of_induced
    (hInd : BoundedInducedUniformGeneration) : BoundedCommutativeWreathOrbitStep := by
  intro B m hm
  obtain ⟨M,hM,hMap⟩ := conjRepresentation_quotient_maps_budget B B m hm
  refine ⟨M,hM,?_⟩
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  filter_upwards [bounded_commutative_compression_capacities_of_induced hInd B (1/(M:ℝ))
    (by positivity)] with s hs
  intro A D _ _ _ _ Q ht hD ρ hρ hTop _ N _ hN hMin hCom hr b J
  let f := ((WreathProduct.map (QuotientGroup.mk' N)).comp ρ).rangeRestrict
  have hKer : f.ker = ((WreathProduct.map (QuotientGroup.mk' N)).comp ρ).ker :=
    MonoidHom.ker_rangeRestrict _
  have capacity (K : Subgroup A) (hEq : K = ((WreathProduct.map (QuotientGroup.mk' N)).comp ρ).ker)
      [K.Normal] : ∃ (p : ℕ) (hp : p.Prime), p ≤ B ∧
        ∃ (hComm : IsMulCommutative K) (hPow : ∀ x : K, x^p = 1),
          Nat.card K ≤ p^(B*s) ∧
            (letI : Fact p.Prime := ⟨hp⟩
             letI : IsMulCommutative K := hComm
             letI := zmodModule hPow
             ∃ n : ℕ, (n:ℝ) ≤ 1/(M:ℝ)*s ∧ SubrepresentationsGeneratedByAtMost
               (conjRepresentation K p).dual n) := by
    subst K
    obtain ⟨p,hp,hpB,hK,hpow,hcard,_,hgen⟩ := hs Q ht hD ρ hρ hTop N hN hMin hCom
    exact ⟨p,hp,hpB,hK,hpow,hcard,hgen⟩
  obtain ⟨p,hp,hpB,hK,hpow,hcard,n,hn,hgen⟩ := capacity f.ker hKer
  let : Fact p.Prime := ⟨hp⟩
  let : IsMulCommutative f.ker := hK
  let := zmodModule hpow
  have hnM : M*n ≤ s := by
    rw [one_div_mul_eq_div] at hn
    have h := (le_div_iff₀ hMr).mp hn
    exact_mod_cast (by simpa only [mul_comm] using h : (M:ℝ)*n ≤ s)
  exact hMap hpB f ((WreathProduct.map (QuotientGroup.mk' N)).comp ρ).rangeRestrict_surjective
    hpow hgen hcard hnM hr J

end Erdos1162

/-- info: 'Erdos1162.bounded_commutative_wreath_orbit_step_of_induced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.bounded_commutative_wreath_orbit_step_of_induced
