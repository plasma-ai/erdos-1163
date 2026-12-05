module

public import Erdos1162.BinaryCharacterColdMarkedRow
public import Erdos1162.BinaryCharacterHotTail
public import Erdos1162.ComparedOrbitDeletion
public import Erdos1162.ElementaryConjugationDualCount
public import Erdos1162.ExteriorKernelCharacterBudget
public import Erdos1162.MarkedExteriorHotTail
import Mathlib.Tactic.Ring

/-!
# Cold-hot comparison for elementary binary kernels

Suppose every subrepresentation of the conjugation dual of an elementary abelian normal `2`-subgroup
`K` of `U` needs at most `t` generators. For some constant `D`, all `J ≤ S_b` satisfying
`FourQuartetColdExterior (Nat.card U) J` obey
`|OrbitQuotientMap J U| ≤ D 2^((51/200)tb) |OrbitQuotientMap J (U ⧸ K)|`. If the quotient admits a
faithful action with the required degree gap and `|Sub(S_n)| ≤ 2^((1/16+δ)n²)` eventually for every
`δ > 0`, the marked-action family ratio is eventually bounded by a constant times `2^(-n/256)/n`
times the sum of unrestricted ratios below `n`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators IsMulCommutative

namespace Erdos1162

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- In cold exteriors, each binary character test costs at most the hot
moment threshold, including on the actual exterior kernel. -/
theorem elementary_binary_quotient_maps_le_cold {U : Type} [Group U] [Finite U]
    (K : Subgroup U) [K.Normal] [IsMulCommutative K] (hpow : ∀ x : K, x^2 = 1) (t : ℕ)
    (hgen : letI := zmodModule hpow
      SubrepresentationsGeneratedByAtMost (conjRepresentation K 2).dual t) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      FourQuartetColdExterior (Nat.card U) J →
        (Nat.card (OrbitQuotientMap J U):ℝ) ≤
          D*(2:ℝ)^((51/200:ℝ)*t*b)*Nat.card (OrbitQuotientMap J (U ⧸ K)) := by
  let Q := U ⧸ K
  let π := QuotientGroup.mk' K
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective K
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let := zmodModule hpow
  let : IsMulCommutative π.ker := by rw [QuotientGroup.ker_mk']; infer_instance
  let e : π.ker ≃* Multiplicative (Additive K) := MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)
  have hsep := separates_of_dual_generators 2 π e (conjRepresentation K 2) id
    (fun g x => by rw [conjRepresentation_apply_eq_ofMul]; rfl) hgen
  let D := Nat.card (OrbitFibre.InvariantKernelSubgroups π) * Nat.card π.ker ^ Group.rank Q
  refine ⟨D,by positivity,?_⟩
  intro b J hJ
  let A : ℝ := (2:ℝ)^((51/200:ℝ)*b)
  have hchar (T : OrbitFibre J Q) : Nat.card (T.exteriorKernel →* Multiplicative (ZMod 2)) ≤ ⌊A⌋₊ := by
    obtain ⟨hle,hidx⟩ := exteriorKernel_index_le T
    exact Nat.le_floor (hJ _ hle (hidx.trans (Nat.card_le_card_of_surjective π hπ)))
  have hcount := quotient_maps_le_of_exterior_character_bound π hπ J hsep hchar
  have hreal : (Nat.card (OrbitQuotientMap J U):ℝ) ≤ (D:ℝ)*(⌊A⌋₊:ℝ)^t *
      Nat.card (OrbitQuotientMap J Q) := by exact_mod_cast hcount
  have hA : A^t = (2:ℝ)^((51/200:ℝ)*t*b) := by
    dsimp [A]
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  apply hreal.trans
  rw [← hA]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by dsimp [A]; positivity)) t)
    (Nat.cast_nonneg D)) (Nat.cast_nonneg _)

/-- A binary elementary compression with a strict weighted degree gap
counts the original marked action in both ambient parities. -/
theorem elementary_binary_short_comparator_forward_row {w v : ℕ}
    (U : Subgroup (Perm (Fin w))) (K : Subgroup U) [K.Normal] [IsMulCommutative K]
    (hpow : ∀ x : K, x^2 = 1) (t : ℕ)
    (hgen : letI := zmodModule hpow
      SubrepresentationsGeneratedByAtMost (conjRepresentation K 2).dual t)
    (f : (U ⧸ K) →* Perm (Fin v)) (hf : Function.Injective f) (hv : v < w)
    (hgap : (51/200:ℝ)*t+1/32+1/8 ≤ (((w-v)/2:ℕ):ℝ)/4)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        D*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  obtain ⟨D,hD,hcount⟩ := elementary_binary_quotient_maps_le_cold K hpow t hgen
  apply local_action_forward_row_of_cold_hot hv U (fun _ => BinaryCharacterHotExterior (Nat.card U))
    (binary_character_hot_exterior_card_eventually (Nat.card U) hcoarse)
  have hrow := binary_character_cold_marked_row U f.range hv D ((51/200:ℝ)*t) hD (by positivity) hgap (by
    intro b J hJ
    have h := hcount b J hJ
    rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at h
    exact h)
  obtain ⟨C,hC,hrow⟩ := hrow
  refine ⟨C,hC,hrow.mono fun b hb => (familyRatio_mono (b+w) ?_).trans hb⟩
  rintro H ⟨u,hu,hnot⟩
  exact ⟨u,hu,fun F hF hi => not_lt.mp fun hbad => hnot ⟨F,hF,hi,hbad⟩⟩

end Erdos1162

/-- info: 'Erdos1162.elementary_binary_short_comparator_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.elementary_binary_short_comparator_forward_row
