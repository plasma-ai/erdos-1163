module

public import Erdos1162.CyclicFourPacketNumerics
public import Erdos1162.EvenRemainderAssembly
import Mathlib.Tactic.Positivity

/-!
# Even forward row for large cyclic-four packets

`cyclic_four_packet_recurrence` shows that for `2^k ≤ n` the family ratio of subgroups of `S_n` with
a large cyclic-four packet is at most `64 / (n + 1)^k` times the sum of the total ratios in degrees
below `n`, with no restriction on the complementary labels. Hence
`large_cyclic_four_packet_even_polynomial` gives every even inverse-polynomial forward bound for
`HasLargeCyclicFourPacket`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- All large cyclic-four packets together give a vanishing coefficient in
the forward recurrence, with no restriction on the complementary labels. -/
theorem cyclic_four_packet_recurrence (k n : ℕ) (hn : 2^k ≤ n) :
    subgroupFamilyRatio n HasLargeCyclicFourPacket ≤
      64/((n+1:ℕ):ℝ)^k * ∑ m ∈ Finset.range n, totalRatio m := by
  classical
  let R (b : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ a, 64*(Nat.log 2 n+1) ≤ a ∧
    ∃ he : b+4*a = n, HasCyclicFourPacket b a ((subgroupDegreeEquiv he).symm H)
  let A (b : Fin n) := {H : Subgroup (Perm (Fin n)) // R b.val H}
  let X := {H : Subgroup (Perm (Fin n)) // HasLargeCyclicFourPacket H}
  let mark (H : X) : Σ b : Fin n, A b := by
    let a := H.property.choose
    have ha : 64*(Nat.log 2 n+1) ≤ a := H.property.choose_spec.1
    let b := H.property.choose_spec.2.choose
    have he : b+4*a = n := H.property.choose_spec.2.choose_spec.choose
    have hb : b < n := by omega
    exact ⟨⟨b,hb⟩,H.val,a,ha,H.property.choose_spec.2.choose_spec⟩
  have hi : Function.Injective mark :=
    fun _ _ h => Subtype.ext (congrArg (fun z : Σ b : Fin n, A b => z.2.val) h)
  have hcard : (Nat.card X:ℝ) ≤ ∑ b : Fin n, (Nat.card (A b):ℝ) := by
    have h := Nat.card_le_card_of_injective mark hi
    rw [Nat.card_sigma] at h
    exact_mod_cast h
  let C := 64/((n+1:ℕ):ℝ)^k
  have hrow (b : Fin n) : (Nat.card (A b):ℝ)/subgroupCountBenchmark n ≤ C*totalRatio b := by
    by_cases h : ∃ a, 64*(Nat.log 2 n+1) ≤ a ∧ b.val+4*a = n
    · obtain ⟨a,ha,he⟩ := h
      let e := subgroupDegreeEquiv he
      have hp (H : A b) : HasCyclicFourPacket b.val a (e.symm H.val) := by
        obtain ⟨a',_,he',hp⟩ := H.property
        have hr : a' = a := by omega
        subst a'
        exact hp
      have h := Nat.card_le_card_of_injective
        (fun H : A b => (⟨e.symm H.val,hp H⟩ : {U // HasCyclicFourPacket b.val a U}))
        (fun _ _ h => Subtype.ext (e.symm.injective (congrArg (fun z : {U // HasCyclicFourPacket b.val a U} => z.val) h)))
      apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) ?_).trans
      · have hr := cyclic_four_packet_ratio_polynomial k b.val a (by rwa [he]) (by rwa [he])
        simpa only [subgroupFamilyRatio,C,he] using hr
      · exact (subgroupCountBenchmark_pos _).le
    · have : IsEmpty (A b) := ⟨fun H => h ⟨H.property.choose,H.property.choose_spec.1,
        H.property.choose_spec.2.choose⟩⟩
      rw [Nat.card_of_isEmpty,Nat.cast_zero,zero_div]
      exact mul_nonneg (by dsimp [C]; positivity) (familyRatio_nonneg _ _)
  have hpos : 0 ≤ subgroupCountBenchmark n := (subgroupCountBenchmark_pos _).le
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hcard hpos).trans
  rw [Finset.sum_div]
  apply (Finset.sum_le_sum (fun b _ => hrow b)).trans_eq
  rw [← Finset.mul_sum]
  exact congrArg (fun r => C*r) (Fin.sum_univ_eq_sum_range (fun m => totalRatio m) n)

/-- The large packet family satisfies every even inverse-polynomial
forward estimate with no restriction on the exterior subgroup. -/
theorem large_cyclic_four_packet_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasLargeCyclicFourPacket H) := by
  intro k
  refine ⟨64,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop (2^k : ℕ)] with n hn
  intro _
  have hsum : (∑ m ∈ Finset.range n, totalRatio m) ≤ evenForwardSum n := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
      (fun m _ _ => familyRatio_nonneg m _)).trans
    exact le_add_of_nonneg_left zero_le_one
  exact (cyclic_four_packet_recurrence k n hn).trans
    (mul_le_mul_of_nonneg_left hsum (by positivity))

/-- info: 'Erdos1162.large_cyclic_four_packet_even_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms large_cyclic_four_packet_even_polynomial

end Erdos1162
