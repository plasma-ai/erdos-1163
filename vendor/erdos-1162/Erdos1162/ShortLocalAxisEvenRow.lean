module

public import Erdos1162.EvenRemainderAssembly
public import Erdos1162.ShortLocalAxisCount
import all Erdos1162.MarkedComparator
import all Erdos1162.CyclicOrbitDeletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Even polynomial forward bound for short local axes

For `w > 0`, suppose `U ≤ S_w` acts on `w - 1` labels with kernel contained in `N ≤ U`. Then
`short_local_axis_even_polynomial` gives the even polynomial forward bound for subgroups inducing
`U` on a labelled support with local kernel containing `N`. For eight-point supports,
`degree_eight_short_axis_even_polynomial` gives the bound for `HasShortAxisEight`, which includes
actions for which a quotient by a normal subgroup inside the local kernel acts faithfully on at most
seven labels, in particular a quotient of order at most seven.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

/-- An axis containing the kernel of an action on one fewer label gives
a polynomial forward bound in even ambient degree. -/
theorem short_local_axis_even_polynomial {w : ℕ} (hw : 0 < w)
    (U : Subgroup (Perm (Fin w))) (N : Subgroup U)
    (p : U →* Perm (Fin (w-1))) (hp : p.ker ≤ N) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalActionOverAxis H u U N) := by
  apply EvenFamilyPolynomialForwardBound.of_exponential_average
    (C := 64 * (2 : ℝ)^(w+4)) (c := 1/16) (by positivity) (by norm_num)
  filter_upwards [eventually_ge_atTop (max w 2),
    eventually_shifted_pow_le_mul_two_rpow 1 (w+4) (c := 1/8) (by norm_num)]
    with n hn hpoly
  intro hEven
  replace hpoly : ((n+1:ℕ):ℝ)^(w+4)*(2:ℝ)^(-(1/8:ℝ)*n) ≤
      ((1+1:ℕ):ℝ)^(w+4)*(2:ℝ)^(-((1/8:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/8:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/8:ℝ)*n/2+-(1/8)*n = -((1/8)/2)*n by ring] at h
  let b := n-w
  let m := n-1
  have hnb : b+w = n := by dsimp [b]; omega
  have hm : m+1 = n := by dsimp [m]; omega
  have hmb : b+(w-1) = m := by dsimp [b,m]; omega
  have hodd : m % 2 = 1 := by
    obtain ⟨k,hk⟩ := hEven
    dsimp [m]
    omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnm : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show n ≤ 2*m by dsimp [m]; omega)
  let P (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalActionOverAxis H u U N
  have hc : Nat.card {H : Subgroup (Perm (Fin n)) // P n H} ≤
      n.descFactorial w * Nat.card (Subgroup (Perm (Fin m))) := by
    have h := card_local_actions_over_axis_le b w (w-1) U N p hp
    rwa [hmb, hnb] at h
  have hbench : subgroupCountBenchmark m / subgroupCountBenchmark n ≤
      64 * ((n+1:ℕ):ℝ)^3 * (2:ℝ)^(-(1/8:ℝ)*n) := by
    have he : (m : ℝ) + 2 = ((n+1:ℕ):ℝ) := by
      rw [← hm]
      push_cast
      ring
    have h := benchmark_predecessor_div_le_parity m
    rw [hm, he, hodd, Nat.cast_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity))
  have hmark : (n.descFactorial w : ℝ) ≤ ((n+1:ℕ):ℝ)^w := by
    exact_mod_cast (Nat.descFactorial_le_pow n w).trans (Nat.pow_le_pow_left (by omega) _)
  have hlead : subgroupFamilyRatio n (P n) ≤
      ((n+1:ℕ):ℝ)^w * (subgroupCountBenchmark m / subgroupCountBenchmark n) *
        subgroupFamilyRatio m (fun _ => True) := by
    have hcount : (Nat.card {H : Subgroup (Perm (Fin n)) // P n H} : ℝ) ≤
        ((n+1:ℕ):ℝ)^w * Nat.card (Subgroup (Perm (Fin m))) := by
      have hcast : (Nat.card {H : Subgroup (Perm (Fin n)) // P n H} : ℝ) ≤
          (n.descFactorial w : ℝ) * Nat.card (Subgroup (Perm (Fin m))) := by
        exact_mod_cast hc
      exact hcast.trans (mul_le_mul_of_nonneg_right hmark (by positivity))
    rw [subgroupFamilyRatio]
    apply (div_le_div_of_nonneg_right hcount (subgroupCountBenchmark_pos _).le).trans_eq
    simp only [subgroupFamilyRatio, Nat.card_subtype_true]
    field_simp [ne_of_gt (subgroupCountBenchmark_pos m)]
  have hcoef : ((n+1:ℕ):ℝ)^w * (64 * ((n+1:ℕ):ℝ)^3 * (2:ℝ)^(-(1/8:ℝ)*n)) ≤
      64 * (2:ℝ)^(w+4) * (2:ℝ)^(-(1/16:ℝ)*n) / n := by
    apply (le_div_iff₀ hnR).mpr
    calc
      _ ≤ ((n+1:ℕ):ℝ)^w * (64 * ((n+1:ℕ):ℝ)^3 * (2:ℝ)^(-(1/8:ℝ)*n)) *
          ((n+1:ℕ):ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast (show n ≤ n+1 by omega)
      _ = 64 * (((n+1:ℕ):ℝ)^(w+4) * (2:ℝ)^(-(1/8:ℝ)*n)) := by
        rw [show w+4 = w+3+1 by omega, pow_succ, pow_add]
        ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hpoly (by norm_num : (0:ℝ) ≤ 64)
        simpa only [Nat.reduceAdd, Nat.cast_ofNat, ← mul_assoc,
          show (1/8:ℝ)/2 = 1/16 by norm_num] using h
  have hmRatio : subgroupFamilyRatio m (fun _ => True) ≤
      ∑ i ∈ Finset.range n, subgroupFamilyRatio i (fun _ => True) :=
    Finset.single_le_sum (f := fun i => subgroupFamilyRatio i (fun _ => True))
      (fun i _ => familyRatio_nonneg i _) (Finset.mem_range.mpr (by omega))
  exact hlead.trans (mul_le_mul ((mul_le_mul_of_nonneg_left hbench (by positivity)).trans hcoef)
    hmRatio (familyRatio_nonneg m _) (by positivity))

/-- A local axis has a shorter action if it contains the kernel of some
permutation representation on seven labels. -/
def HasShortAxisEight {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n),
    InducesLocalAction H u U ∧
      ∃ p : U →* Perm (Fin 7), p.ker ≤ localKernel H u U

/-- Every actual eight-point orbit axis admitting seven-label
compression lies in a polynomially negligible even family. -/
theorem degree_eight_short_axis_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasShortAxisEight H) := by
  let (U : Subgroup (Perm (Fin 8))) : Finite (U →* Perm (Fin 7)) :=
    Finite.of_injective (fun f : U →* Perm (Fin 7) => (f : U → Perm (Fin 7)))
      DFunLike.coe_injective
  let T := Σ U : Subgroup (Perm (Fin 8)), U →* Perm (Fin 7)
  let : Finite T := inferInstanceAs (Finite (Σ U : Subgroup (Perm (Fin 8)), U →* Perm (Fin 7)))
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) :=
    ∃ u, InducesLocalActionOverAxis H u t.1 t.2.ker
  have hrow (t : T) : EvenFamilyPolynomialForwardBound (P t) :=
    short_local_axis_even_polynomial (by decide : 0 < 8) t.1 t.2.ker t.2 le_rfl
  apply (even_family_polynomial_exists_finite P hrow).mono
  intro n _ H h
  obtain ⟨U, u, hU, p, hp⟩ := h
  exact ⟨⟨U,p⟩,u,hU,hp⟩

/-- A faithful permutation representation of the actual quotient
supplies a shorter local action after padding its labels. -/
theorem hasShortAxisEight_of_quotient_action {n v : ℕ}
    (H : Subgroup (Perm (Fin n))) (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n)
    (hu : InducesLocalAction H u U) (N : Subgroup U) [N.Normal]
    (hN : N ≤ localKernel H u U) (hv : v ≤ 7)
    (f : (U ⧸ N) →* Perm (Fin v)) (hf : Function.Injective f) : HasShortAxisEight H := by
  let j : Fin v ↪ Fin 7 := Fin.castLEEmb hv
  let g := (Perm.viaEmbeddingHom j).comp f
  have hg : Function.Injective g := (Perm.viaEmbeddingHom_injective j).comp hf
  refine ⟨U, u, hu, g.comp (QuotientGroup.mk' N), ?_⟩
  intro a ha
  have h : g (QuotientGroup.mk' N a) = 1 := ha
  rw [← map_one g] at h
  exact hN ((QuotientGroup.eq_one_iff a).mp (hg h))

/-- In particular, every actual quotient of order at most seven admits
the regular representation padded to seven labels. -/
theorem hasShortAxisEight_of_quotient_card_le {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n)
    (hu : InducesLocalAction H u U) (N : Subgroup U) [N.Normal]
    (hN : N ≤ localKernel H u U) (hd : Nat.card (U ⧸ N) ≤ 7) : HasShortAxisEight H := by
  let Q := U ⧸ N
  let e := Finite.equivFin Q
  let f := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom Q Q)
  exact hasShortAxisEight_of_quotient_action H U u hu N hN hd f
    (e.permCongrHom.injective.comp (MulAction.toPerm_injective (α := Q) (β := Q)))

/-- info: 'Erdos1162.degree_eight_short_axis_even_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms degree_eight_short_axis_even_polynomial

end Erdos1162
