module

public import Erdos1162.FixedWidthColdBudget
public import Erdos1162.JointCharacterBudget
public import Erdos1162.OrbitDeletion
public import Erdos1162.OrbitFibreMoment
public import Erdos1162.RemainderCount

/-!
# Cold comparison for four-quartet marked actions

Defines `FourQuartetCharacterComparison` using comparator width and binary and ternary character
exponents `(4,4,0)`, `(6,3,1)` or `(8,2,1)`. `FourQuartetColdExterior d J` requires at most
`2^{(51/200)b}` binary characters on each subgroup of index at most `d` in `J ≤ S_b`. Assuming the
comparison for `U ≤ S₁₆`, `four_quartet_cold_marked_comparison` gives `v < 16` and `K` such that,
for all large `b`, the family ratio with exterior cold at index bound `|U|` is at most `K·2^{-b/64}`
times the subgroup count ratio at `b+v`.
-/

public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

local notation "ordinaryRatio" => fun n : ℕ =>
  (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n

/-- The allowed quartet comparisons retain their literal quotient actions. -/
@[expose] def FourQuartetCharacterComparison (U : Subgroup (Perm (Fin 16))) : Prop :=
  ∃ (v t₂ t₃ : ℕ) (V : Subgroup (Perm (Fin v))) (D : ℕ),
    ((v = 4 ∧ t₂ = 4 ∧ t₃ = 0) ∨ (v = 6 ∧ t₂ = 3 ∧ t₃ = 1) ∨
      (v = 8 ∧ t₂ = 2 ∧ t₃ = 1)) ∧
    ∀ (b M₂ M₃ : ℕ) (J : Subgroup (Perm (Fin b))),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card U →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M₂ ∧
          Nat.card (F →* Multiplicative (ZMod 3)) ≤ M₃) →
      Nat.card (OrbitQuotientMap J U) ≤ D*M₂^t₂*M₃^t₃*Nat.card (OrbitQuotientMap J V)

/-- At modest relative index the exterior's binary character count stays
below the hot moment threshold. -/
@[expose] def FourQuartetColdExterior (d : ℕ) {b : ℕ} (J : Subgroup (Perm (Fin b))) : Prop :=
  ∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ d →
    (Nat.card (F →* Multiplicative (ZMod 2)):ℝ) ≤ (2:ℝ)^((51/200:ℝ)*b)

/-- Pair one binary character with each ternary character in the exterior
charge. -/
noncomputable def fourQuartetColdSlope (t₂ t₃ : ℕ) : ℝ :=
  (51/200:ℝ)*((t₂-t₃:ℕ):ℝ)+(8/15:ℝ)*t₃

private theorem four_quartet_cold_exterior_weight {v t₂ t₃ D : ℕ}
    (U : Subgroup (Perm (Fin 16))) (V : Subgroup (Perm (Fin v))) (ht : t₃ ≤ t₂)
    (hcomp : ∀ (b M₂ M₃ : ℕ) (J : Subgroup (Perm (Fin b))),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card U →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M₂ ∧
          Nat.card (F →* Multiplicative (ZMod 3)) ≤ M₃) →
      Nat.card (OrbitQuotientMap J U) ≤ D*M₂^t₂*M₃^t₃*Nat.card (OrbitQuotientMap J V)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      FourQuartetColdExterior (Nat.card U) J →
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        A*(2:ℝ)^(fourQuartetColdSlope t₂ t₃*b)*Nat.card (OrbitQuotientMap J V) := by
  let d := Nat.card U
  let C : ℕ := 2^d*3^d
  let k := t₂-t₃
  have hk : t₂ = k+t₃ := (Nat.sub_add_cancel ht).symm
  refine ⟨(D:ℝ)*(C:ℝ)^t₃,by positivity,fun b J hCold => ?_⟩
  obtain ⟨M₂,M₃,A₂,A₃,hchar,hM₂,hM₃,_,_,hjoint⟩ :=
    exists_bounded_index_joint_character_budget J d Nat.card_pos
  let q : ℝ := (2:ℝ)^((51/200:ℝ)*b)
  let L := min M₂ ⌊q⌋₊
  have hcap (F : Subgroup (Perm (Fin b))) (hF : F ≤ J) (hi : F.relIndex J ≤ d) :
      Nat.card (F →* Multiplicative (ZMod 2)) ≤ L ∧
        Nat.card (F →* Multiplicative (ZMod 3)) ≤ M₃ :=
    ⟨le_min (hchar F hF hi).1 (Nat.le_floor (hCold F hF hi)),(hchar F hF hi).2⟩
  have hL₀ : (L:ℝ) ≤ (⌊q⌋₊:ℝ) := by exact_mod_cast min_le_right M₂ ⌊q⌋₊
  have hL : (L:ℝ) ≤ q := hL₀.trans (Nat.floor_le (by positivity))
  have hpair₀ : L*M₃ ≤ C*(A₂*A₃) := by
    apply (Nat.mul_le_mul ((min_le_left _ _).trans hM₂) hM₃).trans_eq
    dsimp only [C]
    ring
  have hpair : (L:ℝ)*M₃ ≤ (C:ℝ)*(2:ℝ)^((8/15:ℝ)*b) := by
    have hh : (L:ℝ)*M₃ ≤ (C:ℝ)*((A₂*A₃:ℕ):ℝ) := by exact_mod_cast hpair₀
    exact hh.trans (mul_le_mul_of_nonneg_left
      (natCast_le_two_rpow_eight_fifteenths_mul_of_pow_three_le hjoint) (by positivity))
  have hcost : (L:ℝ)^t₂*(M₃:ℝ)^t₃ ≤ (C:ℝ)^t₃*(2:ℝ)^(fourQuartetColdSlope t₂ t₃*b) := by
    calc
      _ = (L:ℝ)^k*((L:ℝ)*(M₃:ℝ))^t₃ := by
        rw [hk,pow_add,mul_pow,mul_assoc]
      _ ≤ q^k*((C:ℝ)*(2:ℝ)^((8/15:ℝ)*b))^t₃ :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hL k)
          (pow_le_pow_left₀ (by positivity) hpair t₃) (by positivity) (by positivity)
      _ = _ := by
        dsimp only [q]
        rw [mul_pow,mul_left_comm,← Real.rpow_mul_natCast (by norm_num),
          ← Real.rpow_mul_natCast (by norm_num),← Real.rpow_add (by norm_num)]
        congr 2
        dsimp only [fourQuartetColdSlope,k]
        ring
  have hreal : (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      (D:ℝ)*(L:ℝ)^t₂*(M₃:ℝ)^t₃*Nat.card (OrbitQuotientMap J V) := by
    exact_mod_cast hcomp b L M₃ J hcap
  rw [mul_assoc (D:ℝ) ((L:ℝ)^t₂) ((M₃:ℝ)^t₃)] at hreal
  apply hreal.trans
  simpa only [mul_assoc] using (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg D))
    (Nat.cast_nonneg (Nat.card (OrbitQuotientMap J V))))

private theorem four_quartet_extra_placement_le (v : ℕ) (hv : v ≤ 16) (η : ℝ) (hη : 0 ≤ η) :
    ∀ᶠ b : ℕ in atTop,
      ((b+16).descFactorial 16:ℝ)*(2:ℝ)^(η*b) ≤
        ((b+16).descFactorial (16-v):ℝ)*(17:ℝ)^v*(2:ℝ)^((η+1/16)*((b+v:ℕ):ℝ)) := by
  filter_upwards [eventually_shifted_pow_le_mul_two_rpow 16 v
    (c := 1/16) (by norm_num)] with b hpoly
  replace hpoly : ((b+16:ℕ):ℝ)^v*(2:ℝ)^(-(1/16:ℝ)*b) ≤
      ((16+1:ℕ):ℝ)^v*(2:ℝ)^(-((1/16:ℝ)/2)*b) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/16:ℝ)*b))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/16:ℝ)*b/2+-(1/16)*b = -((1/16)/2)*b by ring] at h
  have hdesc : ((b+v).descFactorial v:ℝ) ≤ ((b+16:ℕ):ℝ)^v := by
    exact_mod_cast (Nat.descFactorial_le_pow (b+v) v).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_left hv b) v)
  have hscale : (2:ℝ)^(-((1/16:ℝ)/2)*b) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg b))
  have hplacement : ((b+v).descFactorial v:ℝ)*(2:ℝ)^(-(1/16:ℝ)*b) ≤ (17:ℝ)^v := by
    apply (mul_le_mul_of_nonneg_right hdesc (by positivity)).trans
    rw [show (((16+1:ℕ):ℝ)) = 17 by norm_num] at hpoly
    apply hpoly.trans
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ (17:ℝ)^v)
  have hfactor := Nat.descFactorial_mul_descFactorial (n := b+16) (Nat.sub_le 16 v)
  rw [show b+16-(16-v) = b+v by omega, show 16-(16-v) = v by omega] at hfactor
  have hshift : (2:ℝ)^((η+1/16)*b) ≤ (2:ℝ)^((η+1/16)*((b+v:ℕ):ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_right b v) (by positivity)
  have hsplit : (2:ℝ)^(η*b) = (2:ℝ)^(-(1/16:ℝ)*b)*(2:ℝ)^((η+1/16)*b) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  calc
    _ = ((b+16).descFactorial (16-v):ℝ)*
        (((b+v).descFactorial v:ℝ)*(2:ℝ)^(-(1/16:ℝ)*b))*(2:ℝ)^((η+1/16)*b) := by
      rw [← hfactor,Nat.cast_mul,hsplit]
      ac_rfl
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hplacement (by positivity))
      hshift (by positivity) (by positivity)

/-- Compare the cold portion with the exact count at the earlier degree
retaining the quotient labels. -/
theorem four_quartet_cold_marked_comparison (U : Subgroup (Perm (Fin 16)))
    (hU : FourQuartetCharacterComparison U) :
    ∃ v : ℕ, v < 16 ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+16) (fun H => ∃ u, ∃ hu : InducesLocalAction H u U,
        FourQuartetColdExterior (Nat.card U) (inducedExterior u U ⟨H,hu⟩)) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*ordinaryRatio (b+v) := by
  classical
  obtain ⟨v,t₂,t₃,V,D,hcase,hcomp⟩ := hU
  let η := fourQuartetColdSlope t₂ t₃
  have hη : 0 ≤ η := by dsimp [η,fourQuartetColdSlope]; positivity
  have hv : v < 16 := by rcases hcase with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> decide
  have ht : t₃ ≤ t₂ := by rcases hcase with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ <;> decide
  have hgap : η+1/16+1/8 ≤ ((((16-v)/2:ℕ):ℝ)/4) := by
    rcases hcase with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      norm_num [η,fourQuartetColdSlope]
  obtain ⟨A,hA,hweight⟩ := four_quartet_cold_exterior_weight U V ht hcomp
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget (16-v) (A*(17:ℝ)^v) (η+1/16)
    (by positivity) (by linarith only [hgap])
  refine ⟨v,hv,K,hK,?_⟩
  filter_upwards [four_quartet_extra_placement_le v hv.le η hη,
    (tendsto_add_atTop_nat v).eventually hbudget] with b hplacement hbudget
  let Cold := {J : Subgroup (Perm (Fin b)) // FourQuartetColdExterior (Nat.card U) J}
  let : Fintype Cold := Fintype.ofFinite _
  let : Fintype (Subgroup (Perm (Fin b))) := SetLike.instFintype
  have htail : (∑ J : Cold, (Nat.card (OrbitQuotientMap J.val V):ℝ)) ≤
      Nat.card (Subgroup (Perm (Fin (b+v)))) := by
    let e : Cold ↪ Subgroup (Perm (Fin b)) := ⟨Subtype.val,Subtype.val_injective⟩
    have hall : (∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitQuotientMap J V):ℝ)) ≤
        Nat.card (Subgroup (Perm (Fin (b+v)))) := by
      have h : (∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J V)) ≤
          Nat.card (Subgroup (Perm (Fin (b+v)))) := by
        have hm := orbitQuotientMap_tail_le b v 0 0 V
        rw [show b+(0+1)*v = b+v by omega] at hm
        simpa only [pow_zero,zero_le,ite_true,one_mul] using hm
      exact_mod_cast h
    calc
      _ = ∑ J ∈ (Finset.univ : Finset Cold).map e, (Nat.card (OrbitQuotientMap J V):ℝ) := by
        rw [Finset.sum_map]
        rfl
      _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => by positivity)).trans hall
  have htotal : (∑ J : Cold, (Nat.card (OrbitQuotientMap J.val U):ℝ)) ≤
      A*(2:ℝ)^(η*b)*Nat.card (Subgroup (Perm (Fin (b+v)))) := by
    calc
      _ ≤ ∑ J : Cold, A*(2:ℝ)^(η*b)*Nat.card (OrbitQuotientMap J.val V) :=
        Finset.sum_le_sum (fun J _ => hweight b J.val J.property)
      _ = A*(2:ℝ)^(η*b)*∑ J : Cold, (Nat.card (OrbitQuotientMap J.val V):ℝ) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left htail (by positivity)
  have hmark : (Nat.card {H : Subgroup (Perm (Fin (b+16))) // ∃ u, ∃ hu : InducesLocalAction H u U,
        FourQuartetColdExterior (Nat.card U) (inducedExterior u U ⟨H,hu⟩)}:ℝ) ≤
      ((b+16).descFactorial 16:ℝ)*(A*(2:ℝ)^(η*b)*Nat.card (Subgroup (Perm (Fin (b+v))))) := by
    have hpointed : (Nat.card {H : Subgroup (Perm (Fin (b+16))) // ∃ u, ∃ hu : InducesLocalAction H u U,
          FourQuartetColdExterior (Nat.card U) (inducedExterior u U ⟨H,hu⟩)}:ℝ) ≤
        ((b+16).descFactorial 16:ℝ)*∑ J : Cold, (Nat.card (OrbitQuotientMap J.val U):ℝ) := by
      exact_mod_cast card_subgroups_with_local_action_over_le_sum b 16 U (FourQuartetColdExterior (Nat.card U))
    exact hpointed.trans (mul_le_mul_of_nonneg_left htotal (by positivity))
  have hn := subgroupCountBenchmark_pos (b+16)
  have hexp : (2:ℝ)^(-(((((16-v)/2:ℕ):ℝ)/4-(η+1/16))/2)*((b+v:ℕ):ℝ)) ≤
      (2:ℝ)^(-(1/64:ℝ)*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hd : (1/16:ℝ) ≤ (((((16-v)/2:ℕ):ℝ)/4-(η+1/16))/2) := by linarith only [hgap]
    have hb : (b:ℝ) ≤ ((b+v:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right b v
    linarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) (b+v)),hb,Nat.cast_nonneg (α := ℝ) b]
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hmark hn.le).trans
  calc
    _ = ((((b+16).descFactorial 16:ℝ)*(2:ℝ)^(η*b))*A)*
        Nat.card (Subgroup (Perm (Fin (b+v)))) / subgroupCountBenchmark (b+16) := by congr 1; ac_rfl
    _ ≤ ((((b+16).descFactorial (16-v):ℝ)*(17:ℝ)^v*(2:ℝ)^((η+1/16)*((b+v:ℕ):ℝ)))*A)*
        Nat.card (Subgroup (Perm (Fin (b+v)))) / subgroupCountBenchmark (b+16) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hplacement hA) (by positivity)) hn.le
    _ = ((b+16).descFactorial (16-v):ℝ)*(A*(17:ℝ)^v*(2:ℝ)^((η+1/16)*((b+v:ℕ):ℝ)))*
        Nat.card (Subgroup (Perm (Fin (b+v)))) / subgroupCountBenchmark (b+16) := by congr 1; ac_rfl
    _ ≤ _ := by
      rw [show b+v+(16-v) = b+16 by omega] at hbudget
      exact hbudget.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hK)
        (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le))

/-- info: 'Erdos1162.four_quartet_cold_marked_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms four_quartet_cold_marked_comparison

end Erdos1162
