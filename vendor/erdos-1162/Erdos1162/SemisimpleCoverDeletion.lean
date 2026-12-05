module

public import Erdos1162.SemisimpleCoverWeight
public import Erdos1162.StrictWidthQuotientComparison
public import Erdos1162.SylowPairCover

/-!
# Strict recurrence for semisimple quotient covers

Assume that for every `δ > 0` the number of subgroups of `S_n` is eventually at most
`2^((1/16 + δ) n²)`. If a normal `M ≤ U ≤ S_w` is a direct power of a simple centerless group and
some `C ≤ S_v` with `v < 2⌊w/2⌋` maps onto `U ⧸ M`, `semisimple_cover_strict_recurrence` bounds the
family ratio of subgroups inducing `U` in degree `b + w` by `K 2^(-b/64)` times the subgroup ratio
in degree `b`, for all large `b`. The same holds for a nonabelian minimal normal `M` when `U` is
primitive of even degree, when `M` is 2-transitive, or when `U ≠ S_w` is primitive, `U ⧸ M` is a
`p`-group and `p ∤ C(w,2)`.
-/

public section

open Equiv Filter MulAction

namespace Erdos1162

/-- Below the strict width threshold, a permutation cover of the quotient
provides an exponentially small recurrence in the exterior degree. -/
theorem semisimple_cover_strict_recurrence
    {w v : ℕ} (U : Subgroup (Perm (Fin w))) (M : Subgroup U) [M.Normal]
    (D : DirectPowerDecomposition M) (C : Subgroup (Perm (Fin v)))
    (p : C →* U ⧸ M) (hp : Function.Surjective p) (hv : v < 2*(w/2))
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+w) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*
          ((Nat.card (Subgroup (Perm (Fin b))):ℝ)/subgroupCountBenchmark b) := by
  let B := semisimpleCoverWeight (U ⧸ M) D 0
  have hgap : (0:ℝ)+(v:ℝ)/8 < ((w/2:ℕ):ℝ)/4 := by
    have h : (v:ℝ) < 2*((w/2:ℕ):ℝ) := by exact_mod_cast hv
    linarith
  have hmargin : (1/64:ℝ) ≤ (((w/2:ℕ):ℝ)/4-0-(v:ℝ)/8)/6 := by
    have h : (v:ℝ)+1 ≤ 2*((w/2:ℕ):ℝ) := by exact_mod_cast hv
    linarith
  have hweight : ∀ b : ℕ, ∀ J : Subgroup (Perm (Fin b)),
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        (B:ℝ)*((b+1:ℕ):ℝ)^(2*D.n)*(2:ℝ)^((0:ℝ)*b)*
          Nat.card (OrbitQuotientMap J C) := by
    intro b J
    have h := orbitQuotientMap_le_semisimple_cover J M D C p hp
    rw [zero_mul,Real.rpow_zero,mul_one]
    exact_mod_cast (by
      simpa only [B,semisimpleCoverWeight,Nat.zero_add,one_pow,mul_one] using h :
      Nat.card (OrbitQuotientMap J U) ≤ B*(b+1)^(2*D.n)*Nat.card (OrbitQuotientMap J C))
  obtain ⟨K,hK,hrow⟩ := strict_width_quotient_comparison_recurrence w v (2*D.n) U C
    B 0 (by positivity) hgap (Eventually.of_forall hweight) hcoarse
  refine ⟨K,hK,hrow.mono fun b hb => hb.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _
    (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos b).le)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right hmargin (Nat.cast_nonneg (α := ℝ) b)]

/-- At even degree, a primitive action with a nonabelian minimal normal
subgroup admits the strict semisimple recurrence. -/
theorem even_primitive_nonabelian_minimal_normal_recurrence
    {w : ℕ} (hw : 0 < w) (he : Even w) (U : Subgroup (Perm (Fin w)))
    (hU : IsPreprimitive U (Fin w)) (M : Subgroup U) [M.Normal]
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M)
    (hnc : ¬ IsMulCommutative M)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+w) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*
          ((Nat.card (Subgroup (Perm (Fin b))):ℝ)/subgroupCountBenchmark b) := by
  obtain ⟨D,C,p,hp,_⟩ := primitive_nonabelian_minimal_normal_cover hw U hU M hmin hnc
  obtain ⟨k,hk⟩ := he
  exact semisimple_cover_strict_recurrence U M D C p hp (by omega) hcoarse

/-- Double transitivity of a nonabelian minimal normal subgroup saves two
labels, including when the original degree is odd. -/
theorem two_transitive_minimal_normal_recurrence
    {w : ℕ} (hw : 2 ≤ w) (U : Subgroup (Perm (Fin w))) (M : Subgroup U) [M.Normal]
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M)
    (hnc : ¬ IsMulCommutative M) (hM : IsMultiplyPretransitive M (Fin w) 2)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+w) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*
          ((Nat.card (Subgroup (Perm (Fin b))):ℝ)/subgroupCountBenchmark b) := by
  obtain ⟨D⟩ := nonempty_directPowerDecomposition_of_minimal M hnc hmin
  obtain ⟨C,p,hp⟩ := quotient_has_two_transitive_comparator hw U M hM
  exact semisimple_cover_strict_recurrence U M D C p hp (by omega) hcoarse

/-- For a prime-power quotient, the Sylow fixed-pair criterion gives the
strict recurrence on two fewer labels. -/
theorem primitive_minimal_normal_sylow_pair_recurrence
    {w p : ℕ} (hw : 2 ≤ w) (hp : p.Prime)
    (U : Subgroup (Perm (Fin w))) (M : Subgroup U) [M.Normal]
    (hU : IsPreprimitive U (Fin w)) (hproper : U ≠ ⊤)
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M)
    (hnc : ¬ IsMulCommutative M) (hQ : IsPGroup p (U ⧸ M)) (hpair : ¬ p ∣ w.choose 2)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+w) (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*
          ((Nat.card (Subgroup (Perm (Fin b))):ℝ)/subgroupCountBenchmark b) := by
  obtain ⟨D⟩ := nonempty_directPowerDecomposition_of_minimal M hnc hmin
  obtain ⟨C,f,hf⟩ := quotient_has_sylow_pair_comparator hp U M hU hproper hQ hpair
  exact semisimple_cover_strict_recurrence U M D C f hf (by omega) hcoarse

end Erdos1162

/-- info: 'Erdos1162.even_primitive_nonabelian_minimal_normal_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.even_primitive_nonabelian_minimal_normal_recurrence
