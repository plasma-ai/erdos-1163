module

public import Erdos1162.BinaryDegreeFourPriority
public import Erdos1162.DegreeEightTwoGroupExcess
import Mathlib.Tactic

/-!
# Degree reduction of the binary excess and Normal-F profiles

For transitive 2-groups of degree `n > 2`, the excess classification follows from the degree-sixteen
and degree-thirty-two cases and a bound of `n/4` on the ambient normal generation number of every
normal subgroup for `n ≥ 64` (`excessProfile_of_remaining_degrees`). The quotient logarithm bound
holds at degree four (`normalFTarget_degree_four`). Assuming the excess classification in every
degree above two, the quotient bounds at eight, sixteen and thirty-two imply the bounds in all
degrees above two (`normalFTarget_of_degree_cells`).
-/

@[expose] public section

open Equiv

namespace Erdos1162.BinaryNormalF

/-- The excess classification for transitive binary permutation groups of degree `n`. -/
def ExcessClassificationAtDegree (n : ℕ) : Prop :=
  ∀ (G : Subgroup (Perm (Fin n))), IsPGroup 2 G →
    (∀ x y : Fin n, ∃ g : G, g.val x = y) →
    (∃ N : Subgroup G, N.Normal ∧ (n : ℝ) / 4 < normalGenerationNumber N) →
    ∃ i : ℕ, (i = 1 ∨ i = 2) ∧ HasExcess G n i ∧ n ≤ 32 ∧
      (i = 1 → ∀ V : Subgroup G, V.Normal → (n : ℝ) / 4 < normalGenerationNumber V → V = ⊤) ∧
      (i = 2 → n = 8 ∨ n = 16 ∨ n = 32)

/-- The quotient logarithm bounds for transitive binary groups of degree `n`
with excess one or two. -/
def QuotientLogBoundAtDegree (n : ℕ) : Prop :=
  ∀ (G : Subgroup (Perm (Fin n))), IsPGroup 2 G →
    (∀ x y : Fin n, ∃ g : G, g.val x = y) →
    ∀ i : ℕ, (i = 1 ∨ i = 2) → HasExcess G n i →
      ∀ (N : Subgroup G) [N.Normal],
        (¬ ∀ x y : G ⧸ N, x * y = y * x) →
        (i = 1 → Group.rank (G ⧸ N) = Group.rank G) →
        ∃ (F : Subgroup (G ⧸ N)) (e : ℝ), F.Normal ∧
          ((i = 2 ∧ n = 8 ∧ N = ⊥ ∧ F = ⊤ ∧ e = 3) ∨
            (i = 1 ∧ e = 1) ∨ (i = 2 ∧ e = 5 / 4)) ∧
          commutatorLog F + e * centralizerLog F ≤ (n : ℝ) / 2 ∧
          centralizerLog F ≤ (n : ℝ) / 4

/-- A transitive binary action of degree between three and sixty-three has one of the four small degrees. -/
theorem binary_degree_eq_four_eight_sixteen_or_thirtyTwo {n : ℕ}
    (G : Subgroup (Perm (Fin n))) (hG : IsPGroup 2 G)
    (htrans : ∀ x y : Fin n, ∃ g : G, g.val x = y) (hn : 2 < n) (hsmall : n < 64) :
    n = 4 ∨ n = 8 ∨ n = 16 ∨ n = 32 := by
  let : MulAction.IsPretransitive G (Fin n) := ⟨htrans⟩
  let x : Fin n := ⟨0,by omega⟩
  obtain ⟨m,hm⟩ := hG.exists_card_eq
  have hd := (MulAction.stabilizer G x).index_dvd_card
  rw [MulAction.index_stabilizer_of_transitive G x,Nat.card_fin,hm] at hd
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hlo : 2 ≤ k := by
    by_contra! h
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 1 by omega)
    rw [← hk] at hp
    norm_num at hp
    omega
  have hhi : k ≤ 5 := by
    by_contra! h
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) h
    rw [← hk] at hp
    norm_num at hp
    omega
  have hc : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> norm_num at hk <;> omega

/-- The exact Proposition 5.3 interface reduces to two remaining finite degrees
and the large-degree sharp bound. -/
theorem excessProfile_of_remaining_degrees
    (h16 : ExcessClassificationAtDegree 16) (h32 : ExcessClassificationAtDegree 32)
    (hlarge : ∀ n : ℕ, 64 ≤ n → ∀ (G : Subgroup (Perm (Fin n))), IsPGroup 2 G →
      (∀ x y : Fin n, ∃ g : G, g.val x = y) →
      ∀ N : Subgroup G, N.Normal → normalGenerationNumber N ≤ n/4) :
    ∀ n : ℕ, 2 < n → ExcessClassificationAtDegree n := by
  intro n hn G hG htrans hhigh
  by_cases hb : 64 ≤ n
  · obtain ⟨N,hN,hNbig⟩ := hhigh
    have h := hlarge n hb G hG htrans N hN
    have hmul : normalGenerationNumber N * 4 ≤ n := (Nat.le_div_iff_mul_le (by decide)).mp h
    have hreal : (normalGenerationNumber N : ℝ) * 4 ≤ n := by exact_mod_cast hmul
    linarith
  · rcases binary_degree_eq_four_eight_sixteen_or_thirtyTwo G hG htrans hn (by omega)
      with rfl | rfl | rfl | rfl
    · let : MulAction.IsPretransitive G (Fin 4) := ⟨htrans⟩
      obtain ⟨hEx,hwhole⟩ := hasExcess_one_and_eq_top_of_degree_four G hG (by simpa using hhigh)
      exact ⟨1,Or.inl rfl,hEx,by decide,fun _ => by simpa using hwhole,by intro h; omega⟩
    · have htrans' (x y : Fin 8) : ∃ g ∈ G, g x = y := by
        obtain ⟨g,hg⟩ := htrans x y
        exact ⟨g.val,g.property,hg⟩
      obtain ⟨N,hN,hNbig⟩ := hhigh
      have htwo : ((8 : ℕ) : ℝ) / 4 = 2 := by norm_num
      rw [htwo] at hNbig
      have hNbig' : 2 < normalGenerationNumber N := by exact_mod_cast hNbig
      rcases hasExcess_one_or_hasExcess_two_of_degree_eight hG htrans' N hNbig' with hEx | hEx
      · refine ⟨1,Or.inl rfl,hEx,by decide,fun _ V hV hVbig => ?_,by intro h; omega⟩
        apply eq_top_of_hasExcess_one_of_degree_eight hG htrans' hEx
        rw [htwo] at hVbig
        exact_mod_cast hVbig
      · exact ⟨2,Or.inr rfl,hEx,by decide,by intro h; omega,fun _ => Or.inl rfl⟩
    · exact h16 G hG htrans hhigh
    · exact h32 G hG htrans hhigh

/-- At degree four, the full quotient supplies the coefficient-one branch and
excess two is excluded by the ordinary normal-generator bound. -/
theorem normalFTarget_degree_four : QuotientLogBoundAtDegree 4 := by
  intro G hG htrans i hi hexcess N hN hnonab _
  let : N.Normal := hN
  rcases hi with rfl | rfl
  · obtain ⟨hc,hz⟩ := degreeFour_quotient_top_logs G hG N hnonab
    exact ⟨⊤,1,inferInstance,Or.inr (Or.inl ⟨rfl,rfl⟩),by rw [hc,hz]; norm_num,by rw [hz]; norm_num⟩
  · let : MulAction.IsPretransitive G (Fin 4) := ⟨htrans⟩
    obtain ⟨V,hV,hval⟩ := hexcess.1
    let : V.Normal := hV
    have hsmall := degreeFour_normalGen_le_two G hG V
    norm_num at hval
    have : normalGenerationNumber V = 3 := by exact_mod_cast hval
    omega

/-- The degree-eight Normal-F clause only needs the coefficient-one packet in
addition to the already classified degree-eight exception. -/
theorem normalFTarget_degree_eight_of_excess_one
    (hOne : ∀ (G : Subgroup (Perm (Fin 8))), IsPGroup 2 G →
      (∀ x y : Fin 8, ∃ g : G, g.val x = y) → HasExcess G 8 1 →
      ∀ (N : Subgroup G) [N.Normal], (¬ ∀ x y : G ⧸ N, x*y = y*x) →
      Group.rank (G ⧸ N) = Group.rank G →
      ∃ F : Subgroup (G ⧸ N), F.Normal ∧ commutatorLog F + centralizerLog F ≤ 4 ∧ centralizerLog F ≤ 2) :
    QuotientLogBoundAtDegree 8 := by
  intro G hG htrans i hi hexcess N hN hnonab hrank
  let : N.Normal := hN
  rcases hi with rfl | rfl
  · obtain ⟨F,hF,hc,hz⟩ := hOne G hG htrans hexcess N hnonab (hrank rfl)
    exact ⟨F,1,hF,Or.inr (Or.inl ⟨rfl,rfl⟩),by norm_num; exact hc,by norm_num; exact hz⟩
  · have htrans' (x y : Fin 8) : ∃ g ∈ G, g x = y := by
      obtain ⟨g,hg⟩ := htrans x y
      exact ⟨g.val,g.property,hg⟩
    have hQ : ¬ IsMulCommutative (G ⧸ N) := fun h => hnonab h.is_comm.comm
    obtain ⟨hbot,-,-⟩ := eq_bot_and_card_center_eq_two_of_hasExcess_two hG htrans' hexcess N hQ
    obtain ⟨hc,hz⟩ := commutatorLog_add_three_mul_centralizerLog_of_hasExcess_two hG htrans'
      hexcess N hQ
    refine ⟨⊤,3,inferInstance,Or.inl ⟨rfl,rfl,hbot,rfl,rfl⟩,?_,?_⟩
    · norm_num at hc ⊢
      exact hc.le
    · norm_num at hz ⊢
      exact hz

/-- The degree split for the ordinary Normal-F theorem follows from excess
classification, with the literal quotients and rank hypothesis retained. -/
theorem normalFTarget_of_degree_cells
    (hprofile : ∀ n : ℕ, 2 < n → ExcessClassificationAtDegree n)
    (h8 : QuotientLogBoundAtDegree 8) (h16 : QuotientLogBoundAtDegree 16) (h32 : QuotientLogBoundAtDegree 32) :
    ∀ n : ℕ, 2 < n → QuotientLogBoundAtDegree n := by
  intro n hn G hG htrans i hi hexcess N hN hnonab hrank
  obtain ⟨V,hV,hval⟩ := hexcess.1
  have hi_pos : (0 : ℝ) < i := by rcases hi with rfl | rfl <;> norm_num
  have hVbig : (n : ℝ)/4 < normalGenerationNumber V := by linarith
  obtain ⟨_,_,_,hn32,_,_⟩ := hprofile n hn G hG htrans ⟨V,hV,hVbig⟩
  let : N.Normal := hN
  rcases binary_degree_eq_four_eight_sixteen_or_thirtyTwo G hG htrans hn (by omega)
    with rfl | rfl | rfl | rfl
  · exact normalFTarget_degree_four G hG htrans i hi hexcess N hnonab hrank
  · exact h8 G hG htrans i hi hexcess N hnonab hrank
  · exact h16 G hG htrans i hi hexcess N hnonab hrank
  · exact h32 G hG htrans i hi hexcess N hnonab hrank

/-- info: 'Erdos1162.BinaryNormalF.excessProfile_of_remaining_degrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms excessProfile_of_remaining_degrees

/-- info: 'Erdos1162.BinaryNormalF.normalFTarget_of_degree_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalFTarget_of_degree_cells

end Erdos1162.BinaryNormalF
