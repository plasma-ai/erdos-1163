module

public import Erdos1162.BinaryPositiveDegreeAssembly
public import Erdos1162.NormalSubgroupPriority
public import Erdos1162.QuotientLogarithmBounds
import Mathlib.Tactic

/-! Quotient bounds for the first three priority cases of a transitive binary group. -/

@[expose] public section

open Equiv

namespace Erdos1162

open BinaryNormalF

variable {n : ℕ} {G : Subgroup (Perm (Fin n))}

private theorem two_lt_degree_of_noncommutative_quotient (N : Subgroup G) [N.Normal]
    (hQ : ¬ IsMulCommutative (G ⧸ N)) : 2 < n := by
  by_contra! hn
  let : IsMulCommutative (Perm (Fin n)) :=
    Equiv.Perm.isMulCommutative_iff_card_le_two.mpr (by simpa using hn)
  let : IsMulCommutative G :=
    ⟨⟨fun x y => Subtype.ext (mul_comm' x.val y.val)⟩⟩
  exact hQ ⟨⟨fun x y => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N y
    rw [← map_mul, ← map_mul, mul_comm' a b]⟩⟩

private theorem exists_normalGenerationNumber_gt_of_quotient (N : Subgroup G) [N.Normal]
    (h : ∃ V : Subgroup (G ⧸ N), V.Normal ∧ (n : ℝ) / 4 < normalGenerationNumber V) :
    ∃ M : Subgroup G, M.Normal ∧ (n : ℝ) / 4 < normalGenerationNumber M := by
  obtain ⟨V, hV, hbig⟩ := h
  let q := QuotientGroup.mk' N
  have hq := QuotientGroup.mk'_surjective N
  let := hV.comap q
  refine ⟨V.comap q, inferInstance, hbig.trans_le ?_⟩
  have hle := normalGenerationNumber_map_le q hq (V.comap q)
  rw [Subgroup.map_comap_eq_self_of_surjective hq] at hle
  exact_mod_cast hle

/-- A nonabelian quotient of priority zero has every normal generation number
at most one quarter of the degree, under the excess classification. -/
theorem normalGenerationNumber_le_of_priority_zero
    (hG : IsPGroup 2 G) (htrans : ∀ x y : Fin n, ∃ g : G, g.val x = y)
    (hclass : 2 < n → ExcessClassificationAtDegree n) (N : Subgroup G) [hN : N.Normal]
    (hzero : priority n G ⟨N, hN⟩ = 0) (hQ : ¬ IsMulCommutative (G ⧸ N))
    (V : Subgroup (G ⧸ N)) [hV : V.Normal] :
    (normalGenerationNumber V : ℝ) ≤ (n : ℝ) / 4 := by
  by_contra! hbig
  obtain ⟨i, hi, hEx, _, _, _⟩ :=
    hclass (two_lt_degree_of_noncommutative_quotient N hQ) G hG htrans
      (exists_normalGenerationNumber_gt_of_quotient N ⟨V, hV, hbig⟩)
  rcases hi with rfl | rfl
  · exact hbig.not_ge (normalGenerationNumber_le_of_priority_eq_zero N hQ hzero hEx V hV)
  · exact not_hasExcess_two_of_priority_eq_zero N hQ hzero hEx

/-- Under excess classification and the quotient bounds, priority one gives the
coefficient-one bound with limits one half and one quarter of the degree. -/
theorem quotientLogBound_of_priority_one
    (hG : IsPGroup 2 G) (htrans : ∀ x y : Fin n, ∃ g : G, g.val x = y)
    (hclass : 2 < n → ExcessClassificationAtDegree n)
    (hbound : 2 < n → QuotientLogBoundAtDegree n) (N : Subgroup G) [hN : N.Normal]
    (hone : priority n G ⟨N, hN⟩ = 1) :
    HasQuotientLogBound (G ⧸ N) 1 ((n : ℝ) / 2) ((n : ℝ) / 4) := by
  obtain ⟨hQ, hEx, hV⟩ := (priority_eq_one_iff N).mp hone
  have hn := two_lt_degree_of_noncommutative_quotient N hQ
  obtain ⟨i, _, hi, _, htop, _⟩ := hclass hn G hG htrans
    (exists_normalGenerationNumber_gt_of_quotient N hV)
  let : Group.IsNilpotent G := hG.isNilpotent
  have hrank := rank_eq_of_hasExcess_one (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N) hEx (htop (hi.unique hEx)) hV
  have hnonab : ¬ ∀ x y : G ⧸ N, x * y = y * x := fun hc => hQ ⟨⟨hc⟩⟩
  obtain ⟨F, e, hF, he, hg, hz⟩ := hbound hn G hG htrans 1 (Or.inl rfl) hEx N hnonab
    (fun _ => hrank)
  rcases he with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
  · omega
  · exact ⟨F, hF, hg, hz⟩
  · omega

/-- Under the quotient bounds, priority two gives the coefficient-five-quarters
bound with limits one half and one quarter of the degree. -/
theorem quotientLogBound_of_priority_two
    (hG : IsPGroup 2 G) (htrans : ∀ x y : Fin n, ∃ g : G, g.val x = y)
    (hbound : 2 < n → QuotientLogBoundAtDegree n) (N : Subgroup G) [hN : N.Normal]
    (htwo : priority n G ⟨N, hN⟩ = 2) :
    HasQuotientLogBound (G ⧸ N) (5 / 4) ((n : ℝ) / 2) ((n : ℝ) / 4) := by
  obtain ⟨hQ, h8, hEx⟩ := (priority_eq_two_iff N).mp htwo
  have hn := two_lt_degree_of_noncommutative_quotient N hQ
  have hnonab : ¬ ∀ x y : G ⧸ N, x * y = y * x := fun hc => hQ ⟨⟨hc⟩⟩
  obtain ⟨F, e, hF, he, hg, hz⟩ := hbound hn G hG htrans 2 (Or.inr rfl) hEx N hnonab
    (fun h => by omega)
  rcases he with ⟨_, h, _, _, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
  · exact (h8 h).elim
  · omega
  · exact ⟨F, hF, hg, hz⟩

end Erdos1162
