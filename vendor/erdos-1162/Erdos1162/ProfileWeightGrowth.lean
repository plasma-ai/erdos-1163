module

public import Erdos1162.ProfileWeights
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Profile weights under added pair orbits

Adding degree-two orbits to a profile lowers its weight by at most a polynomial factor, and
`profileWeight_sum_le_shifted` bounds the total profile weight at rank `R` and parity `ε` by
`2(2(R+h)+2)^(h+1)` times the total weight at rank `R + h` and any parity `ε'`, an active odd marker
being replaced by one additional pair.
-/

public section

open scoped BigOperators

namespace Erdos1162

private def addPairOrbits (h : ℕ) (p : OrbitProfile) : OrbitProfile :=
  (((p.1.1.1,p.1.1.2 + (h + p.2.toNat)),p.1.2),false)

private theorem addPairOrbits_mem {R h : ℕ} {ε ε' : Bool} {p : OrbitProfile}
    (hp : p ∈ profileFiber R ε) : addPairOrbits h p ∈ profileFiber (R+h) ε' := by
  have hr := (mem_profileFiber.mp hp).2
  unfold profileRank lightDegree at hr
  apply mem_profileFiber.mpr
  refine ⟨by simp [addPairOrbits],?_⟩
  simp only [addPairOrbits,profileRank,lightDegree,Bool.toNat_false]
  omega

private theorem orbitWeight_two_le_shifted (a d N : ℕ) (ha : a+d ≤ N) :
    orbitWeight 2 a ≤ (2*((N:ℝ)+1))^d * orbitWeight 2 (a+d) := by
  have hfac : ((a+1).ascFactorial d : ℝ) ≤ ((N:ℝ)+1)^d := by
    exact_mod_cast (Nat.ascFactorial_le_pow_add a d).trans
      (Nat.pow_le_pow_left (ha.trans (Nat.le_succ N)) d)
  have hcancel : orbitWeight 2 a =
      ((2:ℝ)^d * (a+1).ascFactorial d) * orbitWeight 2 (a+d) := by
    unfold orbitWeight
    simp only [Nat.cast_ofNat,one_div,inv_pow,pow_add]
    rw [← Nat.factorial_mul_ascFactorial a d,Nat.cast_mul]
    field_simp
  rw [hcancel,mul_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (by positivity))
    (by unfold orbitWeight; positivity)

private theorem profileWeight_le_addPairOrbits {R h : ℕ} {ε : Bool} {p : OrbitProfile}
    (hp : p ∈ profileFiber R ε) :
    profileWeight p ≤ (2*((R+h:ℕ):ℝ)+2)^(h+1) * profileWeight (addPairOrbits h p) := by
  let A : ℝ := orbitWeight 8 p.1.1.1.1 * orbitWeight 24 p.1.1.1.2
  let B : ℝ := orbitWeight 384 p.1.2
  let a := p.1.1.2
  let d := h+p.2.toNat
  let N := R+h
  let X : ℝ := 2*((N:ℝ)+1)
  have ha : a+d ≤ N := by
    have hr := (mem_profileFiber.mp hp).2
    unfold profileRank lightDegree at hr
    dsimp only [a,d,N]
    omega
  have hd : d ≤ h+1 := by cases hs : p.2 <;> simp [d,hs]
  have hA : 0 ≤ A := by unfold A orbitWeight; positivity
  have hB : 0 ≤ B := by unfold B orbitWeight; positivity
  have hX : 1 ≤ X := by dsimp [X]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hsmall := orbitWeight_two_le_shifted a d N ha
  have hweight : orbitWeight 2 a ≤ X^(h+1) * orbitWeight 2 (a+d) :=
    hsmall.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX hd)
      (by unfold orbitWeight; positivity))
  have hm : (1/6:ℝ)^p.2.toNat ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hXeq : 2*((R+h:ℕ):ℝ)+2 = X := by dsimp [X,N]; ring
  rw [hXeq]
  change A*orbitWeight 2 a*B*(1/6:ℝ)^p.2.toNat ≤
    X^(h+1)*(A*orbitWeight 2 (a+d)*B*(1/6:ℝ)^0)
  calc
    _ ≤ A*orbitWeight 2 a*B := mul_le_of_le_one_right (by unfold orbitWeight; positivity) hm
    _ ≤ A*(X^(h+1)*orbitWeight 2 (a+d))*B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hweight hA) hB
    _ = _ := by simp only [pow_zero,mul_one]; ring

/-- Adding pairs gives a polynomial comparison of profile weights at a fixed
rank shift. An active odd marker can be replaced by one additional pair. -/
theorem profileWeight_sum_le_shifted (R h : ℕ) (ε ε' : Bool) :
    ∑ p ∈ profileFiber R ε, profileWeight p ≤
      (2*(2*((R+h:ℕ):ℝ)+2)^(h+1)) * ∑ p ∈ profileFiber (R+h) ε', profileWeight p := by
  classical
  let D : ℝ := (2*((R+h:ℕ):ℝ)+2)^(h+1)
  let T := profileFiber (R+h) ε'
  have hslice (s : Bool) :
      ∑ p ∈ (profileFiber R ε).filter (fun p => p.2 = s), profileWeight p ≤
        D*∑ p ∈ T, profileWeight p := by
    let F := (profileFiber R ε).filter (fun p => p.2 = s)
    let f := addPairOrbits h
    have hi : Set.InjOn f F := by
      intro p hp q hq he
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      have he' : p.1.2 = q.1.2 := by
        have hh := congrArg (fun t : OrbitProfile => t.1.2) he
        exact hh
      have hb : p.1.1.1 = q.1.1.1 := by
        have hh := congrArg (fun t : OrbitProfile => t.1.1.1) he
        exact hh
      have ha : p.1.1.2 = q.1.1.2 := by
        apply Nat.add_right_cancel (m := h+s.toNat)
        simpa only [f,addPairOrbits,hp',hq'] using congrArg (fun t : OrbitProfile => t.1.1.2) he
      exact Prod.ext (Prod.ext (Prod.ext hb ha) he') (hp'.trans hq'.symm)
    have hsub : F.image f ⊆ T := by
      intro q hq
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
      exact addPairOrbits_mem (Finset.mem_filter.mp hp).1
    calc
      _ ≤ ∑ p ∈ F, D*profileWeight (f p) :=
        Finset.sum_le_sum fun p hp => profileWeight_le_addPairOrbits (Finset.mem_filter.mp hp).1
      _ = D*∑ p ∈ F.image f, profileWeight p := by
        rw [Finset.mul_sum,Finset.sum_image hi]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => (profileWeight_pos p).le))
        (by dsimp [D]; positivity)
  have hf : (profileFiber R ε).filter (fun p => ¬p.2 = false) =
      (profileFiber R ε).filter (fun p => p.2 = true) := by
    ext p
    cases p.2 <;> simp
  rw [← Finset.sum_filter_add_sum_filter_not (s := profileFiber R ε)
    (p := fun p : OrbitProfile => p.2 = false),hf]
  exact (add_le_add (hslice false) (hslice true)).trans_eq (by dsimp [D,T]; ring)

end Erdos1162
