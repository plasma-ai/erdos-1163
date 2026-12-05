module

public import Erdos1162.ProfileWeights
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weight loss for noncanonical even critical profiles

Defines the noncanonical lift loss `evenCriticalCentralLoss p` of an orbit profile. For `R ≥ 768`,
the weights of the even profiles over `R`, discounted by `2^(-loss)`, sum to at most `2 · 2^(-R/32)`
times their undiscounted sum (`evenProfileWeight_loss_sum_le`). Profiles with at least `R/4`
dihedral orbits are compared with profiles in which dihedral pairs become eight-point orbits, and
the others have loss at least `R/8`.
-/

@[expose] public section

open scoped BigOperators

namespace Erdos1162

/-- The noncanonical lift loss for the physical even critical profile. -/
noncomputable def evenCriticalCentralLoss (p : OrbitProfile) : ℝ :=
  (p.1.1.2:ℝ)/2 + p.1.1.1.2 + p.1.2

private def replaceDihedralByOctets (k : ℕ) (p : OrbitProfile) : OrbitProfile :=
  ((((p.1.1.1.1-2*k,p.1.1.1.2),p.1.1.2),p.1.2+k),p.2)

private theorem replaceDihedralByOctets_mem {R k : ℕ} {p : OrbitProfile}
    (hp : p ∈ profileFiber R false) (h : 2*k ≤ p.1.1.1.1) :
    replaceDihedralByOctets k p ∈ profileFiber R false := by
  obtain ⟨hm,hr⟩ := mem_profileFiber.mp hp
  apply mem_profileFiber.mpr
  refine ⟨hm,?_⟩
  simp only [replaceDihedralByOctets,profileRank,lightDegree] at hr ⊢
  omega

private theorem orbitWeight_shift_exact {d : ℕ} (hd : 0 < d) (a k : ℕ) :
    orbitWeight d a = (d:ℝ)^k * ((a+1).ascFactorial k:ℝ) * orbitWeight d (a+k) := by
  have hd' : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  unfold orbitWeight
  simp only [one_div,inv_pow,pow_add]
  rw [← Nat.factorial_mul_ascFactorial a k,Nat.cast_mul]
  field_simp [hd'.ne']

private theorem high_dihedral_weight_le {R : ℕ} (hR : 768 ≤ R) {p : OrbitProfile}
    (hp : p ∈ profileFiber R false) (hh : R ≤ 4*p.1.1.1.1) :
    profileWeight p ≤ (1/2:ℝ)^(R/16) * profileWeight (replaceDihedralByOctets (R/16) p) := by
  let k := R/16
  let z := p.1.1.1.1
  let w := p.1.2
  let u := z-2*k
  let A : ℝ := (w+1).ascFactorial k
  let B : ℝ := (u+1).ascFactorial (2*k)
  let X := orbitWeight 24 p.1.1.1.2 * orbitWeight 2 p.1.1.2 * (1/6:ℝ)^p.2.toNat
  have hX : 0 ≤ X := by dsimp [X,orbitWeight]; positivity
  have hzu : u+2*k = z := by dsimp [u,z,k]; omega
  have hw : w+k ≤ R := by
    have h := (mem_profileFiber.mp hp).2
    simp only [profileRank,lightDegree] at h
    dsimp [w,k]
    omega
  have hA : A ≤ (R:ℝ)^k := by
    dsimp only [A]
    exact_mod_cast (Nat.ascFactorial_le_pow_add w k).trans (Nat.pow_le_pow_left hw k)
  have hB : ((R:ℝ)/8)^(2*k) ≤ B := by
    have hnat : R ≤ 8*(u+1) := by dsimp [u,z,k]; omega
    have hre : (R:ℝ) ≤ 8*((u:ℝ)+1) := by exact_mod_cast hnat
    have hbase : (R:ℝ)/8 ≤ ((u+1:ℕ):ℝ) := by push_cast; linarith
    apply (pow_le_pow_left₀ (by positivity) hbase _).trans
    dsimp only [B]
    exact_mod_cast Nat.pow_succ_le_ascFactorial (u+1) (2*k)
  have hr : (768:ℝ) ≤ R := by exact_mod_cast hR
  have hbase : (384:ℝ)*R ≤ (1/2:ℝ)*8^2*((R:ℝ)/8)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (Nat.cast_nonneg (α := ℝ) R)]
  have hfac : (384:ℝ)^k*A ≤ (1/2:ℝ)^k*((8:ℝ)^(2*k)*B) := by
    calc
      _ ≤ ((384:ℝ)*R)^k := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hA (by positivity)
      _ ≤ ((1/2:ℝ)*8^2*((R:ℝ)/8)^2)^k := pow_le_pow_left₀ (by positivity) hbase _
      _ = (1/2:ℝ)^k*((8:ℝ)^(2*k)*((R:ℝ)/8)^(2*k)) := by
        simp only [mul_pow,← pow_mul,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (by positivity)) (by positivity)
  have hW : orbitWeight 384 w = (384:ℝ)^k*A*orbitWeight 384 (w+k) :=
    orbitWeight_shift_exact (by decide) w k
  have hZ : orbitWeight 8 u = (8:ℝ)^(2*k)*B*orbitWeight 8 z := by
    simpa only [hzu,B,Nat.cast_ofNat] using orbitWeight_shift_exact (d := 8) (by decide) u (2*k)
  let Y := orbitWeight 8 z * X * orbitWeight 384 (w+k)
  have hY : 0 ≤ Y := by dsimp [Y,orbitWeight]; positivity
  calc
    _ = ((384:ℝ)^k*A)*Y := by
      change orbitWeight 8 z * orbitWeight 24 p.1.1.1.2 * orbitWeight 2 p.1.1.2 *
        orbitWeight 384 w * (1/6:ℝ)^p.2.toNat = _
      rw [hW]
      dsimp only [Y,X]
      ring
    _ ≤ ((1/2:ℝ)^k*((8:ℝ)^(2*k)*B))*Y := mul_le_mul_of_nonneg_right hfac hY
    _ = _ := by
      change _ = (1/2:ℝ)^k * (orbitWeight 8 u * orbitWeight 24 p.1.1.1.2 *
        orbitWeight 2 p.1.1.2 * orbitWeight 384 (w+k) * (1/6:ℝ)^p.2.toNat)
      rw [hZ]
      dsimp only [Y,X]
      ring

private theorem low_dihedral_loss {R : ℕ} {p : OrbitProfile} (hp : p ∈ profileFiber R false)
    (h : ¬ R ≤ 4*p.1.1.1.1) : (R:ℝ) ≤ 8*evenCriticalCentralLoss p := by
  obtain ⟨hm,hr⟩ := mem_profileFiber.mp hp
  have hmark : p.2 = false := by
    cases hpar : p.2 with
    | false => rfl
    | true => cases (hm hpar)
  have hn : R ≤ 4*p.1.1.2+8*p.1.1.1.2+8*p.1.2 := by
    simp only [profileRank,lightDegree,hmark,Bool.toNat_false,Nat.add_zero] at hr
    omega
  have hreal : (R:ℝ) ≤ 4*(p.1.1.2:ℝ)+8*(p.1.1.1.2:ℝ)+8*(p.1.2:ℝ) := by exact_mod_cast hn
  unfold evenCriticalCentralLoss
  linarith

/-- The noncanonical profile loss remains exponential after summing with the
original even profile weights. -/
theorem evenProfileWeight_loss_sum_le {R : ℕ} (hR : 768 ≤ R) :
    (∑ p ∈ profileFiber R false, profileWeight p * (2:ℝ)^(-evenCriticalCentralLoss p)) ≤
      2*(2:ℝ)^(-(R:ℝ)/32) * ∑ p ∈ profileFiber R false, profileWeight p := by
  classical
  let k := R/16
  let s := profileFiber R false
  let High (p : OrbitProfile) : Prop := R ≤ 4*p.1.1.1.1
  let f := replaceDihedralByOctets k
  let X := (2:ℝ)^(-(R:ℝ)/32)
  let W := ∑ p ∈ s, profileWeight p
  let F (p : OrbitProfile) := profileWeight p * (2:ℝ)^(-evenCriticalCentralLoss p)
  have hW : 0 ≤ W := Finset.sum_nonneg fun p _ => (profileWeight_pos p).le
  have hdec : (1/2:ℝ)^k ≤ X := by
    dsimp only [X]
    rw [one_div,inv_pow,← Real.rpow_natCast,← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hn : R ≤ 32*k := by dsimp [k]; omega
    have hreal : (R:ℝ) ≤ 32*(k:ℝ) := by exact_mod_cast hn
    linarith
  have hi : Set.InjOn f (s.filter High) := by
    intro p hp q hq he
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    rcases p with ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩
    rcases q with ⟨⟨⟨⟨a',b'⟩,c'⟩,d'⟩,e'⟩
    simp only [f,replaceDihedralByOctets,Prod.mk.injEq] at he
    rcases he with ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩
    have ha' : a=a' := by dsimp [High,k] at hp' hq' ha; omega
    have hd' : d=d' := Nat.add_right_cancel hd
    simp only [ha',hb,hc,hd',he]
  have hsub : (s.filter High).image f ⊆ s := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hq,hhigh⟩ := Finset.mem_filter.mp hq
    exact replaceDihedralByOctets_mem hq (by dsimp [High,k] at *; omega)
  have hhigh : (∑ p ∈ s.filter High,F p) ≤ X*W := by
    calc
      _ ≤ ∑ p ∈ s.filter High,(1/2:ℝ)^k*profileWeight (f p) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hp,hHigh⟩ := Finset.mem_filter.mp hp
        have h₀ : (2:ℝ)^(-evenCriticalCentralLoss p) ≤ 1 := by
          exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
            (neg_nonpos.mpr (by unfold evenCriticalCentralLoss; positivity))
        exact (mul_le_of_le_one_right (profileWeight_pos p).le h₀).trans (high_dihedral_weight_le hR hp hHigh)
      _ = (1/2:ℝ)^k * ∑ p ∈ (s.filter High).image f,profileWeight p := by
        rw [Finset.mul_sum,Finset.sum_image hi]
      _ ≤ (1/2:ℝ)^k*W := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => (profileWeight_pos p).le)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hdec hW
  have hlow : (∑ p ∈ s.filter (fun p => ¬High p),F p) ≤ X*W := by
    calc
      _ ≤ ∑ p ∈ s.filter (fun p => ¬High p),X*profileWeight p := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hp,hLow⟩ := Finset.mem_filter.mp hp
        have hLoss := low_dihedral_loss hp hLow
        have h₀ : (2:ℝ)^(-evenCriticalCentralLoss p) ≤ X := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          linarith [Nat.cast_nonneg (α := ℝ) R]
        dsimp only [F]
        rw [mul_comm X]
        exact mul_le_mul_of_nonneg_left h₀ (profileWeight_pos p).le
      _ = X*∑ p ∈ s.filter (fun p => ¬High p),profileWeight p := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun p _ _ => (profileWeight_pos p).le)) (by dsimp [X]; positivity)
  change (∑ p ∈ s,F p) ≤ 2*X*W
  rw [← Finset.sum_filter_add_sum_filter_not (s := s) (p := High)]
  exact (add_le_add hhigh hlow).trans_eq (by ring)

end Erdos1162
