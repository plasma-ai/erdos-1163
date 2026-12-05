module

public import Erdos1162.EvenCriticalOrbitTail
public import Erdos1162.EvenFixedPointForward
public import Erdos1162.EvenNativeFrontierPredicates
public import Erdos1162.LargeNaturalAlternatingDeletion
public import Erdos1162.MixedPacketEvenRow
public import Erdos1162.OddPrimitivePredecessor
import all Erdos1162.OddPrimitivePredecessor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Assembly of the even-degree remainder

Defines `evenForwardSum n`, one plus the unrestricted ratios in degrees up to `n`, and
`EvenFamilyPolynomialForwardBound`: for every `k`, at all large even `n` the family ratio is at most
a constant times `evenForwardSum n / (n+1)^k`, a condition closed under subfamilies and unions.
Assuming it for the noncritical binary, positive marker defect, mixed packet, natural alternating
and `OutsideNativeEvenFrontier W` families, the subgroups outside the canonical configuration
embedding satisfy `EvenRemainderHasPolynomialForwardBounds`
(`even_noncanonical_polynomial_of_native_frontier`); some cutoff `W ≥ 5` removes the packet and
alternating inputs (`exists_even_native_frontier_cutoff`).
-/

@[expose] public section

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

/-- The unrestricted degree ratios available to an even-degree forward row. -/
noncomputable def evenForwardSum (n : ℕ) : ℝ :=
  1 + ∑ m ∈ Finset.range (n+1), subgroupFamilyRatio m (fun _ => True)

theorem one_le_evenForwardSum (n : ℕ) : 1 ≤ evenForwardSum n :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun m _ => familyRatio_nonneg m _)

/-- An even family satisfies every fixed inverse polynomial forward bound. -/
def EvenFamilyPolynomialForwardBound (P : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Even n →
    subgroupFamilyRatio n (P n) ≤ C/((n+1:ℕ):ℝ)^k * evenForwardSum n

theorem EvenFamilyPolynomialForwardBound.mono
    {P Q : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop}
    (hQ : EvenFamilyPolynomialForwardBound Q)
    (h : ∀ n, Even n → ∀ H, P n H → Q n H) : EvenFamilyPolynomialForwardBound P := by
  intro k
  obtain ⟨C,hC,hQ⟩ := hQ k
  refine ⟨C,hC,?_⟩
  filter_upwards [hQ] with n hQ
  intro hn
  exact (familyRatio_mono n (h n hn)).trans (hQ hn)

theorem EvenFamilyPolynomialForwardBound.union
    {P Q : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop}
    (hP : EvenFamilyPolynomialForwardBound P) (hQ : EvenFamilyPolynomialForwardBound Q) :
    EvenFamilyPolynomialForwardBound (fun n H => P n H ∨ Q n H) := by
  intro k
  obtain ⟨A,hA,ha⟩ := hP k
  obtain ⟨B,hB,hb⟩ := hQ k
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [ha,hb] with n ha hb
  intro hn
  rw [← familyRatio_split n (fun H => P n H ∨ Q n H) (P n)]
  calc
    _ ≤ subgroupFamilyRatio n (P n) + subgroupFamilyRatio n (Q n) :=
      add_le_add (familyRatio_mono n (fun _ h => h.2))
        (familyRatio_mono n (fun _ h => h.1.resolve_left h.2))
    _ ≤ A/((n+1:ℕ):ℝ)^k*evenForwardSum n+B/((n+1:ℕ):ℝ)^k*evenForwardSum n :=
      add_le_add (ha hn) (hb hn)
    _ = _ := by ring

/-- The exponential average row meets every fixed polynomial bound. -/
theorem EvenFamilyPolynomialForwardBound.of_exponential_average
    {P : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop} {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c)
    (hrow : ∀ᶠ n : ℕ in atTop, Even n → subgroupFamilyRatio n (P n) ≤
      C*(2:ℝ)^(-c*n)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)) :
    EvenFamilyPolynomialForwardBound P := by
  intro k
  refine ⟨C*(2:ℝ)^k,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,hrow,eventually_shifted_pow_le_mul_two_rpow 1 k hc]
    with n hn hrow hpol
  intro he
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
    apply hpol.trans
    simpa using mul_le_of_le_one_right (show 0 ≤ (2:ℝ)^k by positivity) hhalf
  have hsum : (∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)) ≤ evenForwardSum n := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
      (fun m _ _ => familyRatio_nonneg m _)).trans
    exact le_add_of_nonneg_left zero_le_one
  calc
    _ ≤ C*(2:ℝ)^(-c*n)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := hrow he
    _ ≤ (C*((2:ℝ)^k/((n+1:ℕ):ℝ)^k))*evenForwardSum n :=
      mul_le_mul ((div_le_self (by positivity) hnR).trans (mul_le_mul_of_nonneg_left hb hC))
        hsum (Finset.sum_nonneg fun m _ => familyRatio_nonneg m _) (by positivity)
    _ = _ := by ring

/-- A marked natural alternating or symmetric orbit above the chosen cutoff. -/
def HasNativeNaturalAlternatingOrbit (W n : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ w ∈ Finset.Icc W n, HasNaturalAlternatingAction w H

/-- The literal residue after the critical, marker, fixed-point, mixed packet,
and natural alternating families have been removed. -/
def OutsideNativeEvenFrontier (W n : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  H ∉ Set.range (configurationEmbedding n) ∧ ¬ HasEvenCriticalOrbitCover H ∧
    ¬ FitsNativeMarkerProfile H ∧ ¬ HasCommonFixedPoint H ∧
    ¬ HasNativeMixedPacketOrbits H ∧ ¬ HasNativeNaturalAlternatingOrbit W n H

/-- The critical family is counted on its actual marked orbits. -/
theorem even_critical_cover_forward_bound : EvenFamilyPolynomialForwardBound
    (fun n H => HasEvenCriticalOrbitCover H ∧ H ∉ Set.range (configurationEmbedding n)) := by
  intro k
  obtain ⟨C,hC,hrow⟩ := even_noncanonical_orbit_profile_polynomial k
  refine ⟨C,hC,?_⟩
  filter_upwards [hrow] with n hrow
  intro hn
  have hm := familyRatio_mono n
    (P := fun H => HasEvenCriticalOrbitCover H ∧ H ∉ Set.range (configurationEmbedding n))
    (Q := fun H => HasEvenCriticalOrbitCharts H ∧ H ∉ Set.range (configurationEmbedding n))
    (fun _ x => ⟨x.1.hasOrbitCharts,x.2⟩)
  have h := hm.trans (hrow hn)
  exact h.trans (le_mul_of_one_le_right (by positivity) (one_le_evenForwardSum n))

/-- The first even-degree frontier assembly keeps the complement of the
canonical configuration embedding and the actual normalized family inputs. -/
theorem even_noncanonical_polynomial_of_native_frontier (W : ℕ)
    (hbinary : EvenFamilyPolynomialForwardBound (fun _ H => IsNativeNoncriticalBinary H))
    (hmarker : EvenFamilyPolynomialForwardBound (fun _ H => HasNativePositiveMarkerDefect H))
    (hpacket : EvenFamilyPolynomialForwardBound (fun _ H => HasNativeMixedPacketOrbits H))
    (halt : EvenFamilyPolynomialForwardBound (HasNativeNaturalAlternatingOrbit W))
    (houtside : EvenFamilyPolynomialForwardBound (OutsideNativeEvenFrontier W)) :
    EvenRemainderHasPolynomialForwardBounds := by
  have hfixed : EvenFamilyPolynomialForwardBound (fun _ H => HasCommonFixedPoint H) :=
    even_common_fixed_point_polynomial
  have hcovered := even_critical_cover_forward_bound.union
    (hmarker.union (hbinary.union (hfixed.union (hpacket.union (halt.union houtside)))))
  unfold EvenRemainderHasPolynomialForwardBounds
  change EvenFamilyPolynomialForwardBound (fun n H => H ∉ Set.range (configurationEmbedding n))
  apply hcovered.mono
  intro n hn H hH
  by_cases hc : HasEvenCriticalOrbitCover H
  · exact Or.inl ⟨hc,hH⟩
  apply Or.inr
  by_cases hm : HasNativePositiveMarkerDefect H
  · exact Or.inl hm
  apply Or.inr
  by_cases hf : FitsNativeMarkerProfile H
  · exact Or.inl ⟨hf.isNativeFixedPointFreeBinary_of_zero_defect hn hm,hc⟩
  apply Or.inr
  by_cases hx : HasCommonFixedPoint H
  · exact Or.inl hx
  apply Or.inr
  by_cases hp : HasNativeMixedPacketOrbits H
  · exact Or.inl hp
  apply Or.inr
  by_cases ha : HasNativeNaturalAlternatingOrbit W n H
  · exact Or.inl ha
  exact Or.inr ⟨hH,hc,hf,hx,hp,ha⟩

/-- The verified large natural alternating row fixes a cutoff for the
remaining native even frontier. -/
theorem exists_even_native_frontier_cutoff : ∃ W : ℕ, 5 ≤ W ∧
    (EvenFamilyPolynomialForwardBound (fun _ H => IsNativeNoncriticalBinary H) →
    EvenFamilyPolynomialForwardBound (fun _ H => HasNativePositiveMarkerDefect H) →
    EvenFamilyPolynomialForwardBound (OutsideNativeEvenFrontier W) →
    EvenRemainderHasPolynomialForwardBounds) := by
  obtain ⟨W,hW⟩ := large_natural_alternating_orbit_recurrence
  refine ⟨max 5 W,le_max_left _ _,?_⟩
  intro hbinary hmarker houtside
  have hpacket : EvenFamilyPolynomialForwardBound (fun _ H => HasNativeMixedPacketOrbits H) := by
    apply EvenFamilyPolynomialForwardBound.of_exponential_average (C := 4) (c := 1/320) (by norm_num) (by norm_num)
    filter_upwards [mixed_packet_recurrence] with n h
    intro _
    rw [show -(1/320:ℝ)*n = -(n:ℝ)/320 by ring]
    exact h
  have halt : EvenFamilyPolynomialForwardBound (HasNativeNaturalAlternatingOrbit W) := by
    apply EvenFamilyPolynomialForwardBound.of_exponential_average (C := 1) (c := 1/256) (by norm_num) (by norm_num)
    filter_upwards [hW] with n hW
    intro _
    rw [one_mul,show -(1/256:ℝ)*n = -(n:ℝ)/256 by ring]
    exact hW
  apply even_noncanonical_polynomial_of_native_frontier (max 5 W) hbinary hmarker hpacket _ houtside
  apply halt.mono
  intro n _ H h
  obtain ⟨w,hw,h⟩ := h
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hw
  exact ⟨w,Finset.mem_Icc.mpr ⟨(le_max_right ..).trans hlo,hhi⟩,h⟩

end Erdos1162

/-- info: 'Erdos1162.exists_even_native_frontier_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1162.exists_even_native_frontier_cutoff
