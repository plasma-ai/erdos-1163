module

public import Erdos1162.NormalPrimeCycleCharacters
public import Erdos1162.NaturalFourQuotientCount
public import Erdos1162.SevenAdditiveDeletion
public import Erdos1162.PrimeDegreeNonabelianCover
public import Erdos1162.ActualOrbitCutoff
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Ring

/-!
# Forward row for transitive seven-point orbits

Every group of order at most six acts faithfully on five points. A normal subgroup of order seven in
`U ≤ S_7` gives `|OrbitQuotientMap J U| ≤ D 7^⌊b/7⌋ + |OrbitQuotientMap J V|` for some `V ≤ S_5` and
every `J ≤ S_b` (`normal_cycle_seven_quotient_comparison`). Assuming that for every `δ > 0` the
number of subgroups of `S_n` is eventually at most `2^((1/16 + δ) n²)`,
`transitive_seven_forward_row` bounds, for all large `n`, the family ratio of subgroups with a
transitive seven-point orbit by `K 2^(-n/256) / n` times the sum of the total ratios below `n`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

/-- The regular action handles groups with at most five elements. At order
six, the actions on the cosets of a Sylow two and a Sylow three subgroup
are faithful together on five points. -/
private theorem faithful_five_points_of_card_le_six (G : Type) [Group G] [Finite G]
    (hG : Nat.card G ≤ 6) : ∃ f : G →* Perm (Fin 5), Function.Injective f := by
  classical
  let : Fintype G := Fintype.ofFinite G
  by_cases hc : Nat.card G ≤ 5
  · let e : G ↪ Fin 5 := (Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
      exact hc)).some
    exact ⟨(Perm.viaEmbeddingHom e).comp (MulAction.toPermHom G G),
      (Perm.viaEmbeddingHom_injective e).comp MulAction.toPerm_injective⟩
  have hc' : Nat.card G = 6 := by omega
  let P : Sylow 2 G := Classical.choice inferInstance
  let Q : Sylow 3 G := Classical.choice inferInstance
  let A : Subgroup G := P
  let B : Subgroup G := Q
  have hA : Nat.card A = 2 := by
    rw [show Nat.card A = Nat.card P from rfl,P.card_eq_multiplicity,hc']
    decide +kernel
  have hB : Nat.card B = 3 := by
    rw [show Nat.card B = Nat.card Q from rfl,Q.card_eq_multiplicity,hc']
    decide +kernel
  have hIdxA : A.index = 3 := by
    have h := A.card_mul_index
    rw [hA,hc'] at h
    omega
  have hIdxB : B.index = 2 := by
    have h := B.card_mul_index
    rw [hB,hc'] at h
    omega
  let : Fintype (G ⧸ A) := Fintype.ofFinite _
  let : Fintype (G ⧸ B) := Fintype.ofFinite _
  let e : (G ⧸ A) ⊕ (G ⧸ B) ↪ Fin 5 :=
    (Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_sum]
      exact (congrArg₂ (·+·) hIdxA hIdxB).le)).some
  let a := MulAction.toPermHom G (G ⧸ A)
  let b := MulAction.toPermHom G (G ⧸ B)
  let f := (Perm.sumCongrHom (G ⧸ A) (G ⧸ B)).comp (a.prod b)
  refine ⟨(Perm.viaEmbeddingHom e).comp f,(Perm.viaEmbeddingHom_injective e).comp ?_⟩
  apply (MonoidHom.ker_eq_bot_iff f).mp
  apply le_bot_iff.mp
  intro g hg
  have h := Perm.sumCongrHom_injective (show Perm.sumCongrHom _ _ (a g,b g) =
      Perm.sumCongrHom _ _ (1,1) from (show f g = 1 from hg).trans (map_one (Perm.sumCongrHom (G ⧸ A) (G ⧸ B))).symm)
  have hga : a g = 1 := congrArg Prod.fst h
  have hgb : b g = 1 := congrArg Prod.snd h
  have hAg : g ∈ A := A.normalCore_le (by rw [Subgroup.normalCore_eq_ker]; exact hga)
  have hBg : g ∈ B := B.normalCore_le (by rw [Subgroup.normalCore_eq_ker]; exact hgb)
  have h₂ : g^2 = 1 := by
    have h := pow_card_eq_one' (G := A) (x := ⟨g,hAg⟩)
    rw [hA] at h
    exact congrArg Subtype.val h
  have h₃ : g^3 = 1 := by
    have h := pow_card_eq_one' (G := B) (x := ⟨g,hBg⟩)
    rw [hB] at h
    exact congrArg Subtype.val h
  exact Subgroup.mem_bot.mpr (by rwa [pow_succ,h₂,one_mul] at h₃)

/-- A normal regular seven-cycle gives an additive comparison to a faithful
five-label quotient and the bound for onto maps to the original group. -/
theorem normal_cycle_seven_quotient_comparison (U : Subgroup (Perm (Fin 7)))
    (P : Subgroup U) [P.Normal] (hP : Nat.card P = 7) :
    ∃ (V : Subgroup (Perm (Fin 5))) (D : ℕ), ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤ D*7^(b/7) + Nat.card (OrbitQuotientMap J V) := by
  have hp : Nat.Prime 7 := by decide
  have horder := normal_prime_cycle_quotient_card_le hp U P hP
  obtain ⟨f,hf⟩ := faithful_five_points_of_card_le_six (U ⧸ P) horder
  refine ⟨f.range,Nat.card (U ≃* U)+1,fun b J => ?_⟩
  let π := QuotientGroup.mk' P
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective P
  have hker (N : Subgroup U) (hN : N.Normal) (hne : N ≠ ⊥) : π.ker ≤ N := by
    rw [QuotientGroup.ker_mk' P]
    exact normal_prime_cycle_le_nontrivial_normal hp U P hP N hN hne
  have hsplit := card_orbitQuotientMap_le_of_ker_le J π hπ hker
  rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at hsplit
  apply hsplit.trans
  rw [add_comm (Nat.card (OrbitQuotientMap J f.range))]
  exact Nat.add_le_add_right (normal_prime_cycle_epimorphisms_le hp U P hP J) _

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- All literal transitive seven-point actions have one forward row in
both ambient parities. The ordinary coarse count is used for strict covers. -/
theorem transitive_seven_forward_row
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasTransitiveOrbit 7) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  obtain ⟨A,hA,ha⟩ := normal_cycle_seven_recurrence_of_comparison (fun U _ P hP hcard => by
    let := hP
    exact normal_cycle_seven_quotient_comparison U P hcard)
  obtain ⟨B,hB,hb⟩ := bounded_semisimple_cover_forward_row 8 hcoarse
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [ha,hb] with n ha hb
  let S := HasNormalCycleSevenAction (n := n)
  let T := HasBoundedSemisimpleCoverAction 8 (n := n)
  have hmark (H : Subgroup (Perm (Fin n))) (h : HasTransitiveOrbit 7 H) : S H ∨ T H := by
    obtain ⟨U,ht,u,hu⟩ := h
    let := ht
    rcases prime_degree_normal_cycle_or_strict_cover (by decide : Nat.Prime 7) (by decide) U with hN | hC
    · exact Or.inl ⟨U,ht,hN,u,hu⟩
    · exact Or.inr ⟨7,by decide,U,hC,u,hu⟩
  have hsplit : subgroupFamilyRatio n (fun H => S H ∨ T H) ≤
      subgroupFamilyRatio n S + subgroupFamilyRatio n T := by
    rw [← familyRatio_split n (fun H => S H ∨ T H) S]
    exact add_le_add (familyRatio_mono n (fun _ h => h.2))
      (familyRatio_mono n (fun _ h => h.1.resolve_left h.2))
  exact ((familyRatio_mono n hmark).trans hsplit).trans ((add_le_add ha hb).trans_eq (by ring))

/-- info: 'Erdos1162.transitive_seven_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transitive_seven_forward_row

end Erdos1162
