module

public import Erdos1162.FourQuartetColdComparison
public import Erdos1162.FourPairKernelCharacters

/-!
# Cold comparison for four-pair marked actions

`FourPairCharacterComparison U` compares orbit quotient maps to `U ≤ S₈` with those to a four-point
group, at cost `D·M` when `M` bounds binary character counts on subgroups of index at most `|U|` in
the exterior. Under this hypothesis, `four_pair_cold_marked_comparison` gives a fixed `v < 8` and a
constant `K` such that for all large `b`, the family ratio for subgroups inducing `U` with cold
exterior is at most `K·2^{-b/64}` times the subgroup count ratio at `b+v`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter

namespace Erdos1162

local notation "ordinaryRatio" => fun n : ℕ =>
  (Nat.card (Subgroup (Perm (Fin n))):ℝ) / subgroupCountBenchmark n

/-- One bounded-index exterior character and the literal four-point top
suffice for the quotient-map comparison. -/
def FourPairCharacterComparison (U : Subgroup (Perm (Fin 8))) : Prop :=
  ∃ (P : Subgroup (Perm (Fin 4))) (D : ℕ), ∀ (b M : ℕ) (J : Subgroup (Perm (Fin b))),
    (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card U →
      Nat.card (F →* Multiplicative (ZMod 2)) ≤ M) →
    Nat.card (OrbitQuotientMap J U) ≤ D*M*Nat.card (OrbitQuotientMap J P)

private theorem four_pair_extra_placement_le (v : ℕ) (hv : v ≤ 8) (η : ℝ) (hη : 0 ≤ η) :
    ∀ᶠ b : ℕ in atTop,
      ((b+8).descFactorial 8:ℝ)*(2:ℝ)^(η*b) ≤
        ((b+8).descFactorial (8-v):ℝ)*(9:ℝ)^v*(2:ℝ)^((η+1/16)*((b+v:ℕ):ℝ)) := by
  filter_upwards [eventually_shifted_pow_le_mul_two_rpow 8 v
    (c := 1/16) (by norm_num)] with b hpoly
  replace hpoly : ((b+8:ℕ):ℝ)^v*(2:ℝ)^(-(1/16:ℝ)*b) ≤
      ((8+1:ℕ):ℝ)^v*(2:ℝ)^(-((1/16:ℝ)/2)*b) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/16:ℝ)*b))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/16:ℝ)*b/2+-(1/16)*b = -((1/16)/2)*b by ring] at h
  have hdesc : ((b+v).descFactorial v:ℝ) ≤ ((b+8:ℕ):ℝ)^v := by
    exact_mod_cast (Nat.descFactorial_le_pow (b+v) v).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_left hv b) v)
  have hscale : (2:ℝ)^(-((1/16:ℝ)/2)*b) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg b))
  have hplacement : ((b+v).descFactorial v:ℝ)*(2:ℝ)^(-(1/16:ℝ)*b) ≤ (9:ℝ)^v := by
    apply (mul_le_mul_of_nonneg_right hdesc (by positivity)).trans
    rw [show (((8+1:ℕ):ℝ)) = 9 by norm_num] at hpoly
    apply hpoly.trans
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ (9:ℝ)^v)
  have hfactor := Nat.descFactorial_mul_descFactorial (n := b+8) (Nat.sub_le 8 v)
  rw [show b+8-(8-v) = b+v by omega, show 8-(8-v) = v by omega] at hfactor
  have hshift : (2:ℝ)^((η+1/16)*b) ≤ (2:ℝ)^((η+1/16)*((b+v:ℕ):ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_right b v) (by positivity)
  have hsplit : (2:ℝ)^(η*b) = (2:ℝ)^(-(1/16:ℝ)*b)*(2:ℝ)^((η+1/16)*b) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  calc
    _ = ((b+8).descFactorial (8-v):ℝ)*
        (((b+v).descFactorial v:ℝ)*(2:ℝ)^(-(1/16:ℝ)*b))*(2:ℝ)^((η+1/16)*b) := by
      rw [← hfactor,Nat.cast_mul,hsplit]
      ac_rfl
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hplacement (by positivity))
      hshift (by positivity) (by positivity)

/-- The cold part of a four-pair marked action pays its one binary character
by deleting four labels and retaining its literal top action. -/
theorem four_pair_cold_marked_comparison (U : Subgroup (Perm (Fin 8)))
    (hU : FourPairCharacterComparison U) :
    ∃ v : ℕ, v < 8 ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      subgroupFamilyRatio (b+8) (fun H => ∃ u, ∃ hu : InducesLocalAction H u U,
        FourQuartetColdExterior (Nat.card U) (inducedExterior u U ⟨H,hu⟩)) ≤
        K*(2:ℝ)^(-(1/64:ℝ)*b)*ordinaryRatio (b+v) := by
  classical
  obtain ⟨V,D,hcomp⟩ := hU
  let v : ℕ := 4
  let A : ℝ := D
  let η : ℝ := 51/200
  have hv : v < 8 := by decide
  have hη : 0 ≤ η := by norm_num [η]
  have hA : 0 ≤ A := Nat.cast_nonneg D
  have hgap : η+1/16+1/8 ≤ ((((8-v)/2:ℕ):ℝ)/4) := by norm_num [v,η]
  have hweight (b : ℕ) (J : Subgroup (Perm (Fin b))) (hJ : FourQuartetColdExterior (Nat.card U) J) :
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤ A*(2:ℝ)^(η*b)*Nat.card (OrbitQuotientMap J V) := by
    let E : ℝ := (2:ℝ)^(η*b)
    have hchar (F : Subgroup (Perm (Fin b))) (hf : F ≤ J) (hi : F.relIndex J ≤ Nat.card U) :
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ ⌊E⌋₊ :=
      Nat.le_floor (hJ F hf hi)
    have h := hcomp b ⌊E⌋₊ J hchar
    have hr : (Nat.card (OrbitQuotientMap J U):ℝ) ≤ A*(⌊E⌋₊:ℝ)*Nat.card (OrbitQuotientMap J V) := by
      dsimp only [A]
      exact_mod_cast h
    apply hr.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.floor_le (by dsimp [E]; positivity)) hA)
      (Nat.cast_nonneg _)
  obtain ⟨K,hK,hbudget⟩ := strict_width_cold_budget (8-v) (A*(9:ℝ)^v) (η+1/16)
    (by positivity) (by linarith only [hgap])
  refine ⟨v,hv,K,hK,?_⟩
  filter_upwards [four_pair_extra_placement_le v hv.le η hη,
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
  have hmark : (Nat.card {H : Subgroup (Perm (Fin (b+8))) // ∃ u, ∃ hu : InducesLocalAction H u U,
        FourQuartetColdExterior (Nat.card U) (inducedExterior u U ⟨H,hu⟩)}:ℝ) ≤
      ((b+8).descFactorial 8:ℝ)*(A*(2:ℝ)^(η*b)*Nat.card (Subgroup (Perm (Fin (b+v))))) := by
    have hpointed : (Nat.card {H : Subgroup (Perm (Fin (b+8))) // ∃ u, ∃ hu : InducesLocalAction H u U,
          FourQuartetColdExterior (Nat.card U) (inducedExterior u U ⟨H,hu⟩)}:ℝ) ≤
        ((b+8).descFactorial 8:ℝ)*∑ J : Cold, (Nat.card (OrbitQuotientMap J.val U):ℝ) := by
      exact_mod_cast card_subgroups_with_local_action_over_le_sum b 8 U (FourQuartetColdExterior (Nat.card U))
    exact hpointed.trans (mul_le_mul_of_nonneg_left htotal (by positivity))
  have hn := subgroupCountBenchmark_pos (b+8)
  have hexp : (2:ℝ)^(-(((((8-v)/2:ℕ):ℝ)/4-(η+1/16))/2)*((b+v:ℕ):ℝ)) ≤
      (2:ℝ)^(-(1/64:ℝ)*b) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hd : (1/16:ℝ) ≤ (((((8-v)/2:ℕ):ℝ)/4-(η+1/16))/2) := by linarith only [hgap]
    have hb : (b:ℝ) ≤ ((b+v:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right b v
    linarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) (b+v)),hb,Nat.cast_nonneg (α := ℝ) b]
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hmark hn.le).trans
  calc
    _ = ((((b+8).descFactorial 8:ℝ)*(2:ℝ)^(η*b))*A)*
        Nat.card (Subgroup (Perm (Fin (b+v)))) / subgroupCountBenchmark (b+8) := by congr 1; ac_rfl
    _ ≤ ((((b+8).descFactorial (8-v):ℝ)*(9:ℝ)^v*(2:ℝ)^((η+1/16)*((b+v:ℕ):ℝ)))*A)*
        Nat.card (Subgroup (Perm (Fin (b+v)))) / subgroupCountBenchmark (b+8) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hplacement hA) (by positivity)) hn.le
    _ = ((b+8).descFactorial (8-v):ℝ)*(A*(9:ℝ)^v*(2:ℝ)^((η+1/16)*((b+v:ℕ):ℝ)))*
        Nat.card (Subgroup (Perm (Fin (b+v)))) / subgroupCountBenchmark (b+8) := by congr 1; ac_rfl
    _ ≤ _ := by
      rw [show b+v+(8-v) = b+8 by omega] at hbudget
      exact hbudget.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hK)
        (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le))

end Erdos1162
