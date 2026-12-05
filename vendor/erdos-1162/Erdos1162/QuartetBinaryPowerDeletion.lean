module

public import Erdos1162.BinaryCharacterHotTail
public import Erdos1162.FourQuartetColdComparison
public import Erdos1162.MarkedExteriorColdComparison
public import Erdos1162.MarkedExteriorHotTail
public import Erdos1162.ModularInducedGenerators
public import Erdos1162.QuartetBinaryPowerTernaryCapacity
public import Erdos1162.QuartetCharacterCountOfSeparation
public import Erdos1162.QuartetTranslationInducedSeparating
public import Erdos1162.ActualOrbitCutoff
import Mathlib.Tactic.Ring

/-!
# Deletion of quartet systems with a binary power of blocks

`QuartetBinaryPowerLocalAction U` requires `U` to be transitive with a minimal four-point block
having `2^k` translates for some `k ≥ 3`. Under the coarse subgroup bound,
`quartet_binary_power_local_forward_row` eventually bounds the family ratio for subgroups inducing a
fixed such `U` by `K·2^(-n/256)/n` times the sum of the earlier total ratios. For each cutoff `C`,
`bounded_quartet_binary_power_forward_row` gives the same eventual estimate for subgroups having
such an orbit and having every orbit smaller than `C`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

private theorem quartet_binary_power_cold_weight {w v t₂ t₃ D : ℕ}
    (U : Subgroup (Perm (Fin w))) (V : Subgroup (Perm (Fin v))) (ht : t₃ ≤ t₂)
    (hcomp : ∀ (b M₂ M₃ : ℕ) (J : Subgroup (Perm (Fin b))),
      (∀ F : Subgroup (Perm (Fin b)), F ≤ J → F.relIndex J ≤ Nat.card U →
        Nat.card (F →* Multiplicative (ZMod 2)) ≤ M₂ ∧
          Nat.card (F →* Multiplicative (ZMod 3)) ≤ M₃) →
      Nat.card (OrbitQuotientMap J U) ≤ D*M₂^t₂*M₃^t₃*Nat.card (OrbitQuotientMap J V)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      FourQuartetColdExterior (Nat.card U) J →
      (Nat.card (OrbitQuotientMap J U):ℝ) ≤
        A*(2:ℝ)^(((51/200:ℝ)*((t₂-t₃:ℕ):ℝ)+(8/15:ℝ)*t₃)*b)*Nat.card (OrbitQuotientMap J V) := by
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
    exact hh.trans (mul_le_mul_of_nonneg_left (natCast_le_two_rpow_eight_fifteenths_mul_of_pow_three_le hjoint) (by positivity))
  have hcost : (L:ℝ)^t₂*(M₃:ℝ)^t₃ ≤ (C:ℝ)^t₃*(2:ℝ)^(((51/200:ℝ)*((t₂-t₃:ℕ):ℝ)+(8/15:ℝ)*t₃)*b) := by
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
        dsimp only [k]
        ring
  have hreal : (Nat.card (OrbitQuotientMap J U):ℝ) ≤
      (D:ℝ)*(L:ℝ)^t₂*(M₃:ℝ)^t₃*Nat.card (OrbitQuotientMap J V) := by
    exact_mod_cast hcomp b L M₃ J hcap
  rw [mul_assoc (D:ℝ) ((L:ℝ)^t₂) ((M₃:ℝ)^t₃)] at hreal
  apply hreal.trans
  simpa only [mul_assoc] using (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg D))
    (Nat.cast_nonneg (Nat.card (OrbitQuotientMap J V))))

/-- The original quartet system has a power of two at least eight as its
number of blocks. -/
def QuartetBinaryPowerLocalAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (ht : IsPretransitive U (Fin w)) (x : Fin w),
    letI := ht
    ∃ B : Set (Fin w), IsMinimalBlock U x B ∧ Nat.card B = 4 ∧
      ∃ k : ℕ, 3 ≤ k ∧ Nat.card (blockSystem U B) = 2^k

/-- A mark on the actual orbit, including its original quartet blocks. -/
def HasQuartetBinaryPowerOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (w : ℕ) (U : Subgroup (Perm (Fin w))), QuartetBinaryPowerLocalAction U ∧
    ∃ u, InducesLocalAction H u U

/-- The absence of the marked family excludes all pure binary block counts
at least eight on the indicated original quartet system. -/
theorem quartet_top_ne_binary_power_of_no_mark {n w : ℕ} {H : Subgroup (Perm (Fin n))}
    {U : Subgroup (Perm (Fin w))} [IsPretransitive U (Fin w)]
    (u : Fin w ↪ Fin n) (hu : InducesLocalAction H u U) (hH : ¬ HasQuartetBinaryPowerOrbit H)
    (x : Fin w) {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 4)
    (k : ℕ) (hk : 3 ≤ k) : Nat.card (blockSystem U B) ≠ 2^k := by
  intro hs
  exact hH ⟨w,U,⟨inferInstance,x,B,hB,hsize,k,hk,hs⟩,u,hu⟩

set_option maxHeartbeats 600000 in
/-- The binary and ternary character costs fit the sign comparison budget
when the number of blocks is a binary power at least eight. -/
theorem quartet_binary_power_local_forward_row {w : ℕ} (U : Subgroup (Perm (Fin w)))
    (hU : QuartetBinaryPowerLocalAction U)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  obtain ⟨ht,x,B,hB,hsize,k,hk,hs⟩ := hU
  let := ht
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let s := Nat.card (blockSystem U B)
  let t := 2 * Grid.middleLevelNumber 2 k
  have hwidth : 4*s = w := by simpa only [hsize,Nat.card_fin,s] using hB.card_mul_card_blockSystem
  have hs8 : 8 ≤ s := by
    change 8 ≤ Nat.card (blockSystem U B)
    rw [hs]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hs8R : (8:ℝ) ≤ s := by exact_mod_cast hs8
  have hv : 2*s < w := by omega
  have hcap : (t:ℝ) ≤ (3/4:ℝ)*s := by
    have h' : (Grid.middleLevelNumber 2 k:ℝ) ≤ (3/8:ℝ)*s := by
      simpa only [s,hs,Nat.cast_pow,Nat.cast_ofNat,mul_comm] using Grid.middleLevelNumber_two_le hk
    dsimp only [t]
    push_cast
    linarith
  have hu : 1 ≤ t := by
    have hn := Grid.middleLevelNumber_pos (p := 2) (by decide) k
    dsimp only [t]
    omega
  have hBinary := quartet_translation_separates_of_induced_bound U hB hsize (n := t) (by
    intro V _ _ _ H σ hH hRank
    simpa only [hRank,t] using SubrepresentationsGeneratedByAtMost.ind_of_index_eq_pow H σ (hH.trans hs))
  have hTernary := quartet_ternary_ambient_dual_uniform_of_binary_power U hB hsize hs
  let f := quartetSignPermutation U hB hsize (rfl : 2 * Nat.card (blockSystem U B) = 2*s)
  obtain ⟨V,D,hcomp⟩ := quartet_character_count_of_translation_separates U hB hsize
    f (quartetSignPermutation_injective U hB hsize rfl) hBinary hTernary
  obtain ⟨A,hA,hweight⟩ := quartet_binary_power_cold_weight U V hu hcomp
  have hcost : (51/200:ℝ)*((t-1:ℕ):ℝ)+(8/15:ℝ)*((1:ℕ):ℝ) ≤ (23/100:ℝ)*s := by
    have ht : ((t-1:ℕ):ℝ) = (t:ℝ)-1 := by
      simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) hu)
    rw [ht]
    norm_num
    linarith only [hcap,hs8R]
  have hgap : (23/100:ℝ)*s+1/16 ≤ ((((w-2*s)/2:ℕ):ℝ)/4) := by
    rw [show (w-2*s)/2=s by omega]
    linarith only [hs8R]
  let Hot (b : ℕ) (J : Subgroup (Perm (Fin b))) := BinaryCharacterHotExterior (Nat.card U) J
  apply local_action_forward_row_of_cold_hot hv U Hot
    (binary_character_hot_exterior_card_eventually (Nat.card U) hcoarse)
  refine local_action_cold_ratio_eventually hv.le U V (fun b J => ¬ Hot b J) A ((23/100:ℝ)*s)
    hA (by positivity) hgap (fun b J hJ => ?_)
  have hcold : FourQuartetColdExterior (Nat.card U) J := by
    intro F hF hi
    exact not_lt.mp fun h => hJ ⟨F,hF,hi,h⟩
  apply (hweight b J hcold).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hcost (by positivity))) hA)
    (by positivity)

/-- The finite actual cutoff menu of binary powers of quartet blocks has a
single forward row in both ambient parities. -/
theorem bounded_quartet_binary_power_forward_row (C : ℕ)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => HasOrbitCutoff C H ∧ HasQuartetBinaryPowerOrbit H) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  classical
  let T := Σ w : Fin C, {U : Subgroup (Perm (Fin w.val)) // QuartetBinaryPowerLocalAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  choose K hK hrow using fun t : T => quartet_binary_power_local_forward_row t.2.val t.2.property hcoarse
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasOrbitCutoff C H ∧ HasQuartetBinaryPowerOrbit H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t H}
  have hmark (H : Src) : ∃ t : T, P t H.val := by
    obtain ⟨hC,w,U,hU,u,hu⟩ := H.property
    have hlocal := hU
    obtain ⟨ht,x,_⟩ := hU
    have hw := induced_transitive_width_lt_cutoff u x hu ht hC
    exact ⟨⟨⟨w,hw⟩,⟨U,hlocal⟩⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := fun _ _ he =>
    Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) he)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ t, (Nat.card (Rows t):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos _).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
  rfl

/-- info: 'Erdos1162.bounded_quartet_binary_power_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bounded_quartet_binary_power_forward_row

end Erdos1162
