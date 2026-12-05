module

public import Erdos1162.BinaryPositiveDegreeAssembly
public import Erdos1162.NormalGenerationGapAbelianization
public import Erdos1162.QuotientLogarithms
public import Erdos1162.TransitiveTwoGroupNormalGeneration
import Erdos1162.DegreeEightOrdinaryRank
import Mathlib.Tactic

/-! The case split for the excess-one quotient bounds in degree thirty-two. -/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162.BinaryNormalF

/-- A normal subgroup of the finite quotient witnesses the degree-thirty-two bounds with
coefficient one when the sum of the two logarithms is at most sixteen and the
centralizer logarithm is at most eight. -/
def HasUnitWitness {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [Finite (G ⧸ N)] : Prop :=
  ∃ V : Subgroup (G ⧸ N), V.Normal ∧
    commutatorLog V + centralizerLog V ≤ 16 ∧ centralizerLog V ≤ 8

/-- The degree-thirty-two unit witness assertion at rank nine for an elementary
abelian transitive block group on sixteen blocks. -/
def ElementaryRankNineUnitWitness : Prop :=
  ∀ (G : Subgroup (Perm (Fin 32))), IsPGroup 2 G → IsPretransitive G (Fin 32) →
    Group.rank G = 9 →
    ∀ (C : CyclicBlockCoordinates G 2 (Fin 16)),
      IsPretransitive C.blockPerm.range (Fin 16) →
      (∀ u : G, C.blockPerm u ^ 2 = 1) →
      ∀ (N : Subgroup G) [N.Normal], N ≤ commutator G →
        (¬ ∀ a b : G ⧸ N, a * b = b * a) → HasUnitWitness N

/-- The degree-thirty-two unit witness assertion at rank nine when the block kernel
has normal generation number `h` and the transitive block group has rank `t`. -/
def RankNineUnitWitness (h t : ℕ) : Prop :=
  ∀ (G : Subgroup (Perm (Fin 32))), IsPGroup 2 G → IsPretransitive G (Fin 32) →
    Group.rank G = 9 →
    ∀ (C : CyclicBlockCoordinates G 2 (Fin 16)),
      IsPretransitive C.blockPerm.range (Fin 16) →
      normalGenerationNumber C.blockKernel = h → Group.rank C.blockPerm.range = t →
      ∀ (N : Subgroup G) [N.Normal], N ≤ commutator G →
        (¬ ∀ a b : G ⧸ N, a * b = b * a) → HasUnitWitness N

/-- The elementary case and the three kernel and image rank cases give the
degree-thirty-two unit witness for every rank-nine group and nonabelian quotient
whose kernel is contained in the derived subgroup. -/
theorem hasUnitWitness_of_rank_nine
    (helem : ElementaryRankNineUnitWitness) (h₄₆ : RankNineUnitWitness 4 6)
    (h₃₆ : RankNineUnitWitness 3 6) (h₄₅ : RankNineUnitWitness 4 5)
    (G : Subgroup (Perm (Fin 32))) (hG : IsPGroup 2 G) (htrans : IsPretransitive G (Fin 32))
    (hrank : Group.rank G = 9) (N : Subgroup G) [N.Normal] (hN : N ≤ commutator G)
    (hnonab : ¬ ∀ a b : G ⧸ N, a * b = b * a) : HasUnitWitness N := by
  by_contra hwitness
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨C, hC, hB⟩ := exists_cyclicBlockCoordinates_of_isPGroup
    (by norm_num [Nat.card_fin]) htrans hG (Fin 16) (by norm_num [Nat.card_fin])
  have hsq : ¬ ∀ u : G, C.blockPerm u ^ 2 = 1 :=
    fun he => hwitness (helem G hG htrans hrank C hC he N hN hnonab)
  have hnot₄₆ : ¬ (normalGenerationNumber C.blockKernel = 4 ∧ Group.rank C.blockPerm.range = 6) :=
    fun ⟨hh, ht⟩ => hwitness (h₄₆ G hG htrans hrank C hC hh ht N hN hnonab)
  have hnot₃₆ : ¬ (normalGenerationNumber C.blockKernel = 3 ∧ Group.rank C.blockPerm.range = 6) :=
    fun ⟨hh, ht⟩ => hwitness (h₃₆ G hG htrans hrank C hC hh ht N hN hnonab)
  have hnot₄₅ : ¬ (normalGenerationNumber C.blockKernel = 4 ∧ Group.rank C.blockPerm.range = 5) :=
    fun ⟨hh, ht⟩ => hwitness (h₄₅ G hG htrans hrank C hC hh ht N hN hnonab)
  let : Group.IsNilpotent G := hG.isNilpotent
  let : Group.IsNilpotent C.blockPerm.range := hB.isNilpotent
  have hker : normalGenerationNumber C.blockKernel ≤ 4 := by
    simpa only [Nat.card_fin] using C.normalGenerationNumber_le_card_div_four hG hC hsq
      (le_rfl : C.blockKernel ≤ C.blockKernel)
  have himage : Group.rank C.blockPerm.range ≤ 6 := by
    simpa only [normalGenerationNumber_top_eq_rank, Nat.card_fin] using
      normalGenerationNumber_le_card_div_four_add_two hB hC ⊤
  have hsum : 9 ≤ normalGenerationNumber C.blockKernel + Group.rank C.blockPerm.range := by
    simpa only [top_inf_eq, MonoidHom.ker_rangeRestrict,
      Subgroup.map_top_of_surjective _ C.blockPerm.rangeRestrict_surjective,
      normalGenerationNumber_top_eq_rank, hrank] using
      normalGenerationNumber_le_inf_ker_add_map C.blockPerm.rangeRestrict
        C.blockPerm.rangeRestrict_surjective (⊤ : Subgroup G)
  omega

/-- Under the degree-thirty-two excess classification and all four rank-nine cases,
a rank-preserving nonabelian quotient of an excess-one group has a unit witness. -/
theorem hasUnitWitness_of_excess_one
    (helem : ElementaryRankNineUnitWitness) (h₄₆ : RankNineUnitWitness 4 6)
    (h₃₆ : RankNineUnitWitness 3 6) (h₄₅ : RankNineUnitWitness 4 5)
    (hclass : ExcessClassificationAtDegree 32)
    (G : Subgroup (Perm (Fin 32))) (hG : IsPGroup 2 G) (htrans : IsPretransitive G (Fin 32))
    (hexcess : HasExcess G 32 1) (N : Subgroup G) [N.Normal]
    (hrank : Group.rank (G ⧸ N) = Group.rank G)
    (hnonab : ¬ ∀ a b : G ⧸ N, a * b = b * a) : HasUnitWitness N := by
  let : Group.IsNilpotent G := hG.isNilpotent
  obtain ⟨V, hV, hVgen⟩ := hexcess.1
  have hVlarge : (32 : ℝ) / 4 < normalGenerationNumber V := by
    rw [hVgen]
    norm_num
  obtain ⟨i, _, hi, _, honly, _⟩ :=
    hclass G hG (fun x y => htrans.exists_smul_eq x y) ⟨V, hV, hVlarge⟩
  have honly := honly (hi.unique hexcess)
  have htop := honly V hV hVlarge
  have hGrank : Group.rank G = 9 := by
    rw [htop, normalGenerationNumber_top_eq_rank] at hVgen
    norm_num at hVgen
    exact_mod_cast hVgen
  have hN := le_commutator_of_excess_one_rank_eq hG hexcess honly N hrank
  exact hasUnitWitness_of_rank_nine helem h₄₆ h₃₆ h₄₅ G hG htrans hGrank N hN hnonab

end Erdos1162.BinaryNormalF
