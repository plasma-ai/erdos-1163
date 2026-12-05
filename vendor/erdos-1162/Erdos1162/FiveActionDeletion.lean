module

public import Erdos1162.OddPositiveMarkerRow
public import Erdos1162.NormalFiveCycleComparison
public import Erdos1162.FiveAdditiveDeletion
public import Erdos1162.FiveCycleQuotient
public import Erdos1162.PrimeDegreeNonabelianCover
public import Erdos1162.RegularFourCanonicalExclusion
import all Erdos1162.CyclicOrbitDeletion
import all Erdos1162.OddPrimitivePredecessor
import Mathlib.Tactic.Ring

/-!
# Polynomial bounds for transitive five-point orbits

Assuming the coarse count `|Sub(S_n)| ≤ 2^{(1/16+δ)n²}` eventually for every `δ > 0`,
`transitive_five_even_polynomial` shows that the subgroups with a transitive orbit of size five
satisfy every even polynomial forward bound. `transitive_five_odd_polynomial` gives the odd
polynomial forward bounds under the further hypothesis `EvenRemainderHasPolynomialForwardBounds`,
which the regular cyclic-four comparator uses through the even noncanonical predecessor bound.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

private theorem exponential_average_odd_polynomial
    {P : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop} {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c)
    (hrow : ∀ᶠ n : ℕ in atTop, Odd n → subgroupFamilyRatio n (P n) ≤
      C*(2:ℝ)^(-c*n)/n * ∑ m ∈ Finset.range n, totalRatio m) :
    OddFamilyPolynomialForwardBound P := by
  intro k
  refine ⟨C*(2:ℝ)^k,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,hrow,eventually_shifted_pow_le_mul_two_rpow 1 k hc]
    with n hn hrow hpol
  intro ho
  replace hpol : ((n+1:ℕ):ℝ)^k*(2:ℝ)^(-c*n) ≤ ((1+1:ℕ):ℝ)^k*(2:ℝ)^(-(c/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpol (by positivity : (0:ℝ) ≤ (2:ℝ)^(-c*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),show c*n/2+-c*n = -(c/2)*n by ring] at h
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hhalf : (2:ℝ)^(-(c/2)*n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Nat.cast_nonneg _))
  have hb : (2:ℝ)^(-c*n) ≤ (2:ℝ)^k/((n+1:ℕ):ℝ)^k := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact hpol.trans (by
      simpa using mul_le_of_le_one_right (show 0 ≤ (2:ℝ)^k by positivity) hhalf)
  have hsum : 0 ≤ ∑ m ∈ Finset.range n, totalRatio m :=
    Finset.sum_nonneg (fun m _ => familyRatio_nonneg m _)
  calc
    _ ≤ C*(2:ℝ)^(-c*n)/n * ∑ m ∈ Finset.range n, totalRatio m := hrow ho
    _ ≤ (C*((2:ℝ)^k/((n+1:ℕ):ℝ)^k))*(1+∑ m ∈ Finset.range n,totalRatio m) :=
      mul_le_mul ((div_le_self (by positivity) hnR).trans (mul_le_mul_of_nonneg_left hb hC))
        (le_add_of_nonneg_left zero_le_one) hsum (by positivity)
    _ = _ := by ring

private theorem odd_family_polynomial_exists_finite {T : Type} [Finite T]
    (P : T → (n : ℕ) → Subgroup (Perm (Fin n)) → Prop)
    (hP : ∀ t, OddFamilyPolynomialForwardBound (P t)) :
    OddFamilyPolynomialForwardBound (fun n H => ∃ t, P t n H) := by
  classical
  let : Fintype T := Fintype.ofFinite _
  intro k
  choose K hK hrow using fun t => hP t k
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  intro ho
  let Src := {H : Subgroup (Perm (Fin n)) // ∃ t, P t n H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t n H}
  let mark (H : Src) : Σ t : T, Rows t := ⟨H.property.choose,H.val,H.property.choose_spec⟩
  have hi : Function.Injective mark := fun _ _ h =>
    Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) h)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src : ℝ) ≤ ∑ t, (Nat.card (Rows t) : ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t ho)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div]
  rfl

private theorem cyclic_four_comparator_odd_polynomial
    (U : Subgroup (Perm (Fin 5))) (V : Subgroup (Perm (Fin 4)))
    [IsPretransitive V (Fin 4)] [IsCyclic V] (hV : Nat.card V = 4) (D : ℕ)
    (hcomp : ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤ D*5^(b/5) + Nat.card (OrbitQuotientMap J V))
    (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  let P (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u V
  obtain ⟨K,hK,hbound⟩ := five_additive_quotient_comparison_marked_predecessor U V D 1 P
    (fun _ _ h => h) (fun b J => by simpa only [one_mul] using hcomp b J)
  let q (n : ℕ) : ℝ := 64*((n+1:ℕ):ℝ)^8*subgroupFamilyRatio (n-1) (P (n-1))
  have hq := odd_forward_row_of_even_predecessor totalRatio
    (fun n => subgroupFamilyRatio n (P n)) q (fun n => familyRatio_nonneg n _)
    8 64 (by norm_num) (.of_forall fun _ _ => le_rfl) ?_
  swap
  · intro k
    obtain ⟨C,hC,hRow⟩ := heven k
    refine ⟨C,hC,?_⟩
    filter_upwards [hRow] with n hRow
    intro hn
    exact (familyRatio_mono n (fun H ⟨u,hu⟩ =>
      even_regular_cyclic_four_not_canonical hn V hV H u hu)).trans (hRow hn)
  intro k
  obtain ⟨C,hC,hCbound⟩ := hq k
  refine ⟨K*(2:ℝ)^k+C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,hbound,hCbound,
    eventually_shifted_pow_le_mul_two_rpow 1 k (show 0 < (1/256:ℝ) by norm_num)]
    with n hn hbound hCbound hpol
  intro ho
  have hparity : (n-1)%2 = 0 := by
    obtain ⟨i,hi⟩ := ho
    omega
  have hbound' : subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
      K*(2:ℝ)^(-(1/256:ℝ)*n)/n*(∑ m ∈ Finset.range n,totalRatio m) + q n := by
    simpa only [q,hparity,Nat.cast_zero,zero_div,neg_zero,zero_mul,Real.rpow_zero,mul_one,
      Nat.cast_one] using hbound
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hhalf : (2:ℝ)^(-((1/256:ℝ)/2)*n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  let d : ℝ := ((n+1:ℕ):ℝ)^k
  let S : ℝ := 1+∑ m ∈ Finset.range n,totalRatio m
  replace hpol : d*(2:ℝ)^(-(1/256:ℝ)*n) ≤ ((1+1:ℕ):ℝ)^k*(2:ℝ)^(-((1/256:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpol (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/256:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/256:ℝ)*n/2+-(1/256:ℝ)*n = -((1/256:ℝ)/2)*n by ring] at h
  have hb : (2:ℝ)^(-(1/256:ℝ)*n) ≤ (2:ℝ)^k/d := by
    apply (le_div_iff₀ (by dsimp [d]; positivity)).mpr
    rw [mul_comm]
    exact hpol.trans (by
      simpa using mul_le_of_le_one_right (show 0 ≤ (2:ℝ)^k by positivity) hhalf)
  have hs : 0 ≤ ∑ m ∈ Finset.range n,totalRatio m :=
    Finset.sum_nonneg (fun m _ => familyRatio_nonneg m _)
  calc
    _ ≤ K*(2:ℝ)^(-(1/256:ℝ)*n)/n * (∑ m ∈ Finset.range n,totalRatio m) + q n := hbound'
    _ ≤ (K*((2:ℝ)^k/d))*S+C/d*S := add_le_add
      (mul_le_mul ((div_le_self (by positivity) hnR).trans (mul_le_mul_of_nonneg_left hb hK))
        (le_add_of_nonneg_left zero_le_one) hs (by dsimp [d]; positivity)) (hCbound ho)
    _ = _ := by change _ = (K*(2:ℝ)^k+C)/d*S; ring

private theorem normal_five_cycle_local_action_polynomial
    (U : Subgroup (Perm (Fin 5))) (P : Subgroup U) [P.Normal] (hP : Nat.card P = 5) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) ∧
      (EvenRemainderHasPolynomialForwardBounds →
        OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U)) := by
  let D := Nat.card (U ≃* U)+1
  obtain ⟨hcyclic,horder⟩ := five_cycle_normal_quotient_cyclic_and_card U P hP
  by_cases hQ : Nat.card (U ⧸ P) ≤ 2
  · obtain ⟨V,_,_,hV⟩ := normal_cycle_five_quotient_comparison U P hP hQ
    obtain ⟨K,hK,h⟩ := five_additive_quotient_comparison_forward_row U V D 1 (by decide)
      (fun b J => by simpa only [D,one_mul] using hV b J)
    exact ⟨EvenFamilyPolynomialForwardBound.of_exponential_average hK
      (by norm_num : 0 < (1/256:ℝ)) (h.mono fun _ h _ => h),
      fun _ => exponential_average_odd_polynomial hK
        (by norm_num : 0 < (1/256:ℝ)) (h.mono fun _ h _ => h)⟩
  have hQ' : Nat.card (U ⧸ P) = 4 := by
    rcases horder with h | h | h <;> omega
  obtain ⟨V,⟨e⟩,htrans,hV⟩ := normal_cycle_five_quotient_comparison U P hP hQ'.le
  let : IsPretransitive V (Fin 4) := htrans hQ'
  let : IsCyclic (U ⧸ P) := hcyclic
  let : IsCyclic V := isCyclic_of_surjective e.toMonoidHom e.surjective
  have hcard : Nat.card V = 4 := (Nat.card_congr e.toEquiv).symm.trans hQ'
  obtain ⟨K,hK,h⟩ := five_additive_quotient_comparison_even_forward_row U V D 1 (by decide)
    (fun b J => by simpa only [D,one_mul] using hV b J)
  exact ⟨EvenFamilyPolynomialForwardBound.of_exponential_average hK
      (by norm_num : 0 < (1/256:ℝ)) h,
    cyclic_four_comparator_odd_polynomial U V hcard D hV⟩

private theorem transitive_five_local_action_polynomial
    (U : Subgroup (Perm (Fin 5))) [IsPretransitive U (Fin 5)]
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) ∧
      (EvenRemainderHasPolynomialForwardBounds →
        OddFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U)) := by
  rcases prime_degree_normal_cycle_or_strict_cover (by decide : Nat.Prime 5) (by decide) U with h | h
  · obtain ⟨P,hP,hcard⟩ := h
    let := hP
    exact normal_five_cycle_local_action_polynomial U P hcard
  · obtain ⟨K,hK,h⟩ := strict_semisimple_cover_forward_row U h hcoarse
    exact ⟨EvenFamilyPolynomialForwardBound.of_exponential_average hK
      (by norm_num : 0 < (1/256:ℝ)) (h.mono fun _ h _ => h),
      fun _ => exponential_average_odd_polynomial hK
        (by norm_num : 0 < (1/256:ℝ)) (h.mono fun _ h _ => h)⟩

/-- All actual transitive five-point actions satisfy the even polynomial
forward estimates under the ordinary coarse count. -/
theorem transitive_five_even_polynomial
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    EvenFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit 5 H) := by
  let T := {U : Subgroup (Perm (Fin 5)) // IsPretransitive U (Fin 5)}
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.val
  have hrows := even_family_polynomial_exists_finite P (fun t => by
    let := t.property
    exact (transitive_five_local_action_polynomial t.val hcoarse).1)
  apply hrows.mono
  rintro n _ H ⟨U,ht,u,hu⟩
  exact ⟨⟨U,ht⟩,u,hu⟩

/-- All actual transitive five-point actions satisfy the odd polynomial
forward estimates. The regular cyclic-four comparator uses the even
noncanonical predecessor bound. -/
theorem transitive_five_odd_polynomial
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2))
    (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit 5 H) := by
  let T := {U : Subgroup (Perm (Fin 5)) // IsPretransitive U (Fin 5)}
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.val
  have hrows := odd_family_polynomial_exists_finite P (fun t => by
    let := t.property
    exact (transitive_five_local_action_polynomial t.val hcoarse).2 heven)
  apply hrows.mono
  rintro n _ H ⟨U,ht,u,hu⟩
  exact ⟨⟨U,ht⟩,u,hu⟩

/-- info: 'Erdos1162.transitive_five_even_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transitive_five_even_polynomial

/-- info: 'Erdos1162.transitive_five_odd_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transitive_five_odd_polynomial

end Erdos1162
