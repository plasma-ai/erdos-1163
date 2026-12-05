module

public import Erdos1162.AffineWreathOrderBudget
public import Erdos1162.PrimeCharacterBound
public import Erdos1162.SymbolicCycleWreathComparison
import Mathlib.Tactic.Ring

/-!
# Weighted wreath top comparison from a cycle cover

`weighted_wreath_top_comparison_of_cycle_cover`: for an embedding `ρ : A → D ≀_I Q` onto the top
group and surjective on block stabilizers, with an element whose top powers reach every block from
`r` seeds,
`|OrbitQuotientMap J A| ≤ C (b+1)^k 2^(r · affineWreathOrderBudget |D| · b) |OrbitQuotientMap J Q|`
for every `J ≤ S_b`. It combines the symbolic cycle-cover comparison with the ordinary exterior
character estimate.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

open Equiv WreathProduct

private theorem prime_character_product_le_affine_wreath_order_budget (n r b : ℕ) :
    (((n.primeFactorsList.map (fun p => (p^(b/p))^r)).prod:ℕ):ℝ) ≤
      (2:ℝ)^((r:ℝ)*affineWreathOrderBudget n*b) := by
  have listBound (l : List ℕ) (hl : ∀ p ∈ l, p.Prime) :
      (((l.map (fun p => (p^(b/p))^r)).prod:ℕ):ℝ) ≤
        (2:ℝ)^((r:ℝ)*(l.map affinePrimeFactorWeight).sum*b) := by
    induction l with
    | nil => simp
    | cons p l ih =>
      have hp := hl p (by simp)
      have h₁ : (((p^(b/p))^r:ℕ):ℝ) ≤ (2:ℝ)^((r:ℝ)*affinePrimeFactorWeight p*b) := by
        rw [← pow_mul,Nat.cast_pow]
        convert prime_character_power_le_of_logb_slope p b r hp.one_lt.le _
          (affinePrimeFactorWeight_nonneg p) (prime_character_slope_le_affine_weight hp) using 2
        ring
      have h₂ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      simp only [List.map_cons,List.prod_cons,List.sum_cons,Nat.cast_mul]
      refine (mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (Real.rpow_nonneg (by norm_num) _)).trans_eq ?_
      rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 1
      ring
  exact listBound _ (fun _ => Nat.prime_of_mem_primeFactorsList)

/-- The ordinary exterior character estimate gives a real weighted bound
for the symbolic compression product. -/
theorem weighted_wreath_top_comparison_of_cycle_cover
    {A D Q I : Type} [Group A] [Finite A] [Group D] [Finite D]
    [Group Q] [MulAction Q I] [Fintype I] [DecidableEq I]
    (ρ : A →* WreathProduct D Q I) (hρ : Function.Injective ρ)
    (htop : Function.Surjective (rightHom.comp ρ)) (hfull : WreathProduct.SurjectiveOnBlockStabilizers ρ)
    (g : A) {r : ℕ} (seeds : Fin r → I)
    (hcover : ∀ i, ∃ j : Fin r, ∃ n : ℕ, (ρ g).right^n • seeds j = i) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      (Nat.card (OrbitQuotientMap J A):ℝ) ≤ C*((b+1:ℕ):ℝ)^k*
        (2:ℝ)^((r:ℝ)*affineWreathOrderBudget (Nat.card D)*b)*Nat.card (OrbitQuotientMap J Q) := by
  obtain ⟨C,k,hbound⟩ := symbolic_wreath_top_comparison_of_cycle_cover ρ hρ htop hfull g seeds hcover
  refine ⟨C,k,Nat.cast_nonneg _,fun b J => ?_⟩
  let M (p : ℕ) := p^(b/p)
  have hM (p : ℕ) : 1 ≤ M p := by
    by_cases hp : p = 0
    · simp [M,hp]
    · exact Nat.one_le_pow _ _ (by omega)
  have h := hbound b J M hM (fun p F hp _ _ => permutation_prime_character_card_le hp F)
  have hcast : (Nat.card (OrbitQuotientMap J A):ℝ) ≤ (C:ℝ)*((b+1:ℕ):ℝ)^k*
      (((Nat.card D).primeFactorsList.map (fun p => M p^r)).prod:ℕ)*
        Nat.card (OrbitQuotientMap J Q) := by exact_mod_cast h
  exact hcast.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (prime_character_product_le_affine_wreath_order_budget (Nat.card D) r b) (by positivity)) (Nat.cast_nonneg _))

end Erdos1162

/-- info: 'Erdos1162.weighted_wreath_top_comparison_of_cycle_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.weighted_wreath_top_comparison_of_cycle_cover
