module

public import Erdos1162.MinimalNormalSubgroup
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.RelSeries

/-! Chief series of a group, their levels and split levels.

A chief series of a group `G` is a chain `1 = G₀ < G₁ < ⋯ < Gₙ = G` of normal subgroups of `G`
such that no normal subgroup of `G` lies strictly between consecutive terms. Every finite group
has one. The levels `L_d = G_{min(d, n)}` run through the series and stay at `G` after step `n`;
since each step at least doubles the order, `2 ^ n ≤ |G|`. The split level `M_d` lies between
`L_d` and `L_{d+1}`: it is `L_{d+1}` if the image of `L_{d+1}` in `G ⧸ L_d` is abelian, and `L_d`
otherwise. The step from `L_d` to `M_d` has an abelian layer, and in a finite group the step from
`M_d` to `L_{d+1}` has a layer that is trivial or a power of a simple group. -/

@[expose] public section

namespace Erdos1162

open Subgroup

/-- A chief series of a group `G`: a chain `1 = G₀ < G₁ < ⋯ < Gₙ = G` of normal subgroups of `G`
such that no normal subgroup of `G` lies strictly between consecutive terms. -/
structure ChiefSeries (G : Type*) [Group G] where
  /-- The terms `G₀, …, Gₙ` of the series, as a relation series in the lattice of normal
  subgroups of `G` in which each term is covered by the next. -/
  series : RelSeries {p : {H : Subgroup G // H.Normal} × {H : Subgroup G // H.Normal} | p.1 ⋖ p.2}
  /-- The first term `G₀` is the trivial subgroup. -/
  head_eq_bot : series.head.1 = ⊥
  /-- The last term `Gₙ` is the whole group. -/
  last_eq_top : series.last.1 = ⊤

/-- Every finite group has a chief series. -/
theorem nonempty_chiefSeries (G : Type*) [Group G] [Finite G] : Nonempty (ChiefSeries G) := by
  -- Build a series from `1` to every normal subgroup `N`, by induction on `N`.
  suffices h : ∀ (N : Subgroup G) (hN : N.Normal),
      ∃ s : RelSeries {p : {H : Subgroup G // H.Normal} × {H : Subgroup G // H.Normal} |
        p.1 ⋖ p.2}, s.head.1 = ⊥ ∧ s.last = ⟨N, hN⟩ by
    obtain ⟨s, h0, h1⟩ := h ⊤ inferInstance
    exact ⟨⟨s, h0, by rw [h1]⟩⟩
  intro N
  induction N using WellFoundedLT.induction with
  | ind N ih =>
    intro hN
    by_cases hbot : N = ⊥
    · subst hbot
      exact ⟨RelSeries.singleton _ ⟨⊥, hN⟩, rfl, rfl⟩
    -- Append `N` to a series ending at a maximal normal subgroup `K < N`.
    obtain ⟨K, ⟨hKn, hKN⟩, hKmax⟩ := (wellFounded_gt (α := Subgroup G)).has_min
      {K | K.Normal ∧ K < N} ⟨⊥, inferInstance, bot_lt_iff_ne_bot.mpr hbot⟩
    obtain ⟨s, h0, h1⟩ := ih K hKN hKn
    refine ⟨s.snoc ⟨N, hN⟩ ?_, by rw [RelSeries.head_snoc]; exact h0, RelSeries.last_snoc _ _ _⟩
    rw [h1]
    change (⟨K, hKn⟩ : {H : Subgroup G // H.Normal}) ⋖ ⟨N, hN⟩
    exact ⟨hKN, fun C hKC hCN => hKmax C.1 ⟨C.2, hCN⟩ hKC⟩

/-- A chief series of a finite group `G`, chosen once and for all. -/
noncomputable def chiefSeries (G : Type*) [Group G] [Finite G] : ChiefSeries G :=
  (nonempty_chiefSeries G).some

namespace ChiefSeries

variable {G : Type*} [Group G]

/-- The length `n` of a chief series `1 = G₀ < ⋯ < Gₙ = G`. -/
abbrev length (s : ChiefSeries G) : ℕ :=
  s.series.length

/-- The level `L_d = G_{min(d, n)}` of a chief series `1 = G₀ < ⋯ < Gₙ = G` at a natural
number `d`. -/
def level (s : ChiefSeries G) (d : ℕ) : Subgroup G :=
  (s.series ⟨min d s.length, Nat.lt_succ_of_le (min_le_right d s.length)⟩).1

/-- Every level of a chief series is a normal subgroup. -/
instance level_normal (s : ChiefSeries G) (d : ℕ) : (s.level d).Normal :=
  (s.series _).2

/-- The level `L_0` of a chief series is the trivial subgroup. -/
theorem level_zero (s : ChiefSeries G) : s.level 0 = ⊥ := by
  rw [← s.head_eq_bot]
  change (s.series _).1 = (s.series 0).1
  congr 2

/-- The level `L_d` of a chief series of length `n` is the whole group when `n ≤ d`. -/
theorem level_eq_top_of_length_le (s : ChiefSeries G) {d : ℕ} (h : s.length ≤ d) :
    s.level d = ⊤ := by
  rw [← s.last_eq_top]
  change (s.series _).1 = (s.series (Fin.last _)).1
  congr 2
  exact Fin.ext (min_eq_right h)

/-- Below the length, each level is covered by the next among the normal subgroups. -/
private theorem covBy_level (s : ChiefSeries G) {d : ℕ} (h : d < s.length) :
    (⟨s.level d, inferInstance⟩ : {H : Subgroup G // H.Normal}) ⋖
      ⟨s.level (d + 1), inferInstance⟩ := by
  have h1 : (⟨min d s.length, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (s.length + 1)) =
      Fin.castSucc ⟨d, h⟩ := Fin.ext (min_eq_left h.le)
  have h2 : (⟨min (d + 1) s.length, Nat.lt_succ_of_le (min_le_right _ _)⟩ :
      Fin (s.length + 1)) = Fin.succ ⟨d, h⟩ := Fin.ext (min_eq_left h)
  change s.series ⟨min d s.length, Nat.lt_succ_of_le (min_le_right _ _)⟩ ⋖
    s.series ⟨min (d + 1) s.length, Nat.lt_succ_of_le (min_le_right _ _)⟩
  rw [h1, h2]
  exact s.series.step ⟨d, h⟩

/-- Below the length, each level is strictly contained in the next. -/
private theorem level_lt_level_succ (s : ChiefSeries G) {d : ℕ} (h : d < s.length) :
    s.level d < s.level (d + 1) :=
  (covBy_level s h).1

/-- Below the length, a normal subgroup between two consecutive levels is one of them. -/
private theorem eq_level_or_eq_level_succ (s : ChiefSeries G) {d : ℕ} (h : d < s.length)
    {K : Subgroup G} [hK : K.Normal] (h1 : s.level d ≤ K) (h2 : K ≤ s.level (d + 1)) :
    K = s.level d ∨ K = s.level (d + 1) := by
  rcases h1.lt_or_eq with h1 | h1
  · exact Or.inr (h2.lt_or_eq.resolve_left fun h2 => (covBy_level s h).2 (c := ⟨K, hK⟩) h1 h2)
  · exact Or.inl h1.symm

/-- Each level of a chief series is contained in the next. -/
private theorem level_le_level_succ (s : ChiefSeries G) (d : ℕ) : s.level d ≤ s.level (d + 1) := by
  by_cases h : d < s.length
  · exact (level_lt_level_succ s h).le
  · rw [level_eq_top_of_length_le s (by omega), level_eq_top_of_length_le s (by omega)]

/-- The length `n` of a chief series of a finite group `G` satisfies `2 ^ n ≤ |G|`. -/
theorem two_pow_length_le_natCard [Finite G] (s : ChiefSeries G) : 2 ^ s.length ≤ Nat.card G := by
  -- Each step at least doubles the order.
  have key (d : ℕ) (hd : d ≤ s.length) : 2 ^ d ≤ Nat.card (s.level d) := by
    induction d with
    | zero => rw [level_zero, card_bot, pow_zero]
    | succ d ih =>
      have hlt := level_lt_level_succ s (by omega : d < s.length)
      obtain ⟨m, hm⟩ := card_dvd_of_le hlt.le
      have hm2 : 2 ≤ m := by
        have h1 := card_lt_of_lt hlt
        have h0 : 0 < Nat.card (s.level (d + 1)) := Nat.card_pos
        by_contra hm2
        interval_cases m <;> simp_all
      rw [hm, pow_succ]
      exact Nat.mul_le_mul (ih (by omega)) hm2
  have := key s.length le_rfl
  rwa [level_eq_top_of_length_le s le_rfl, card_top] at this

/-- In a finite group `G`, the level `L_d` of a chief series is `G` once `⌊log₂ |G|⌋ ≤ d`. -/
theorem level_eq_top_of_log_le [Finite G] (s : ChiefSeries G) {d : ℕ}
    (hd : Nat.log 2 (Nat.card G) ≤ d) : s.level d = ⊤ :=
  s.level_eq_top_of_length_le
    ((Nat.le_log_of_pow_le one_lt_two (two_pow_length_le_natCard s)).trans hd)

/-- In a finite group `G`, the level `L_d` of a chief series is `G` once `log₂ |G| ≤ d`. -/
theorem level_eq_top_of_logb_le [Finite G] (s : ChiefSeries G) {d : ℕ}
    (hd : Real.logb 2 (Nat.card G) ≤ d) : s.level d = ⊤ := by
  refine s.level_eq_top_of_length_le ?_
  have h : (s.length : ℝ) ≤ Real.logb 2 (Nat.card G) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by exact_mod_cast Nat.card_pos),
      Real.rpow_natCast]
    exact_mod_cast two_pow_length_le_natCard s
  exact_mod_cast h.trans hd

/-- In a finite group `G`, the level `L_B` of a chief series is `G` for every `B ≥ |G|`. -/
theorem level_eq_top_of_card_le [Finite G] (s : ChiefSeries G) {B : ℕ} (hB : Nat.card G ≤ B) :
    s.level B = ⊤ :=
  s.level_eq_top_of_length_le
    (s.length.lt_two_pow_self.le.trans ((two_pow_length_le_natCard s).trans hB))

open scoped Classical in
/-- The split level `M_d` of a chief series: `L_{d+1}` if the image of `L_{d+1}` in `G ⧸ L_d` is
abelian, and `L_d` otherwise. -/
noncomputable def splitLevel (s : ChiefSeries G) (d : ℕ) : Subgroup G :=
  if IsMulCommutative ((s.level (d + 1)).map (QuotientGroup.mk' (s.level d))) then
    s.level (d + 1)
  else
    s.level d

/-- Every split level of a chief series is a normal subgroup. -/
instance splitLevel_normal (s : ChiefSeries G) (d : ℕ) : (s.splitLevel d).Normal := by
  unfold splitLevel
  split_ifs <;> infer_instance

/-- The split level `M_d` is `L_{d+1}` when the image of `L_{d+1}` in `G ⧸ L_d` is abelian. -/
private theorem splitLevel_of_isMulCommutative (s : ChiefSeries G) {d : ℕ}
    (h : IsMulCommutative ((s.level (d + 1)).map (QuotientGroup.mk' (s.level d)))) :
    s.splitLevel d = s.level (d + 1) :=
  ite_eq_left h

/-- The split level `M_d` is `L_d` when the image of `L_{d+1}` in `G ⧸ L_d` is not abelian. -/
private theorem splitLevel_of_not_isMulCommutative (s : ChiefSeries G) {d : ℕ}
    (h : ¬IsMulCommutative ((s.level (d + 1)).map (QuotientGroup.mk' (s.level d)))) :
    s.splitLevel d = s.level d :=
  ite_eq_right h

/-- The split level `M_d` contains the level `L_d`. -/
theorem level_le_splitLevel (s : ChiefSeries G) (d : ℕ) : s.level d ≤ s.splitLevel d := by
  unfold splitLevel
  split_ifs
  exacts [level_le_level_succ s d, le_rfl]

/-- The split level `M_d` is contained in the level `L_{d+1}`. -/
theorem splitLevel_le_level_succ (s : ChiefSeries G) (d : ℕ) :
    s.splitLevel d ≤ s.level (d + 1) := by
  unfold splitLevel
  split_ifs
  exacts [le_rfl, level_le_level_succ s d]

/-- The image of the split level `M_d` in `G ⧸ L_d` is abelian. -/
theorem isMulCommutative_map_splitLevel (s : ChiefSeries G) (d : ℕ) :
    IsMulCommutative ((s.splitLevel d).map (QuotientGroup.mk' (s.level d))) := by
  by_cases hab : IsMulCommutative ((s.level (d + 1)).map (QuotientGroup.mk' (s.level d)))
  · rwa [splitLevel_of_isMulCommutative s hab]
  · rw [splitLevel_of_not_isMulCommutative s hab, QuotientGroup.map_mk'_self]
    exact ⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩

/-- In a finite group, the image of the level `L_{d+1}` in the quotient by the split level `M_d`
is trivial or a power of a simple group. -/
theorem isTrivialOrPowerOfSimple_map_splitLevel [Finite G] (s : ChiefSeries G) (d : ℕ) :
    IsTrivialOrPowerOfSimple ((s.level (d + 1)).map (QuotientGroup.mk' (s.splitLevel d))) := by
  -- Replace `M_d` by the level it equals.
  suffices h : ∀ (B : Subgroup G) [B.Normal], s.splitLevel d = B →
      IsTrivialOrPowerOfSimple ((s.level (d + 1)).map (QuotientGroup.mk' B)) from h _ rfl
  intro B _ hB
  by_cases hab : IsMulCommutative ((s.level (d + 1)).map (QuotientGroup.mk' (s.level d)))
  · rw [splitLevel_of_isMulCommutative s hab] at hB
    subst hB
    exact Or.inl (QuotientGroup.map_mk'_self _)
  rw [splitLevel_of_not_isMulCommutative s hab] at hB
  subst hB
  -- The layer is nonabelian, so `d` is below the length.
  have hd : d < s.length := by
    by_contra hd
    have he : s.level (d + 1) = s.level d := by
      rw [level_eq_top_of_length_le s (by omega), level_eq_top_of_length_le s (by omega)]
    rw [he, QuotientGroup.map_mk'_self] at hab
    exact hab ⟨⟨fun _ _ => Subsingleton.elim _ _⟩⟩
  -- By the correspondence theorem, the layer is a minimal normal subgroup of `G ⧸ L_d`.
  refine Or.inr (nonempty_directPowerDecomposition_of_minimal _ hab fun K hK hKE => ?_)
  have h1 := QuotientGroup.le_comap_mk' (s.level d) K
  have h2 : K.comap (QuotientGroup.mk' (s.level d)) ≤ s.level (d + 1) := by
    have := comap_mono (f := QuotientGroup.mk' (s.level d)) hKE
    rwa [QuotientGroup.comap_map_mk', sup_of_le_right (level_le_level_succ s d)] at this
  rw [← map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) K]
  rcases eq_level_or_eq_level_succ s hd h1 h2 with h | h
  · exact Or.inl (by rw [h, QuotientGroup.map_mk'_self])
  · exact Or.inr (by rw [h])

end ChiefSeries

end Erdos1162
