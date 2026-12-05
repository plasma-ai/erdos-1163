module

public import Erdos1162.QuotientLogarithms
public import Erdos1162.RelativeBurnsideIndex
import Erdos1162.RelativeBurnsideExact
import Mathlib.Tactic

/-! Quotient logarithm bounds from orders of derived subgroups and centres. -/

@[expose] public section

open scoped commutatorElement

namespace Erdos1162

/-- A group satisfies the quotient logarithm bound if a normal subgroup has the
given weighted bound on its commutator and centralizer logs and the given centralizer bound. -/
def HasQuotientLogBound (Q : Type*) [Group Q] (e a c : ℝ) : Prop :=
  ∃ F : Subgroup Q, F.Normal ∧ commutatorLog F + e * centralizerLog F ≤ a ∧ centralizerLog F ≤ c

/-- A group isomorphism carries a normal witness and preserves both logarithm bounds. -/
theorem HasQuotientLogBound.of_mulEquiv {Q H : Type*} [Group Q] [Group H]
    (e : Q ≃* H) {a b c : ℝ} (h : HasQuotientLogBound Q a b c) :
    HasQuotientLogBound H a b c := by
  obtain ⟨F, hF, hg, hz⟩ := h
  let D := F.map (e : Q →* H)
  have hcomm : (⁅F, (⊤ : Subgroup Q)⁆ : Subgroup Q).map (e : Q →* H) = ⁅D, ⊤⁆ := by
    rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ e.surjective]
  have hcent : (Subgroup.centralizer (F : Set Q)).map (e : Q →* H) = Subgroup.centralizer (D : Set H) := by
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    constructor
    · rintro ⟨z, hz, he⟩
      have hzy : z = y := e.injective he
      subst z
      apply Subgroup.mem_centralizer_iff.mpr
      rintro _ ⟨z, hz', rfl⟩
      change e z * e y = e y * e z
      simpa only [map_mul] using congrArg e (Subgroup.mem_centralizer_iff.mp hz z hz')
    · intro hy
      refine ⟨y, ?_, rfl⟩
      apply Subgroup.mem_centralizer_iff.mpr
      intro z hz
      apply e.injective
      simpa only [map_mul] using
        Subgroup.mem_centralizer_iff.mp hy (e z) (Subgroup.mem_map_of_mem (e : Q →* H) hz)
  have hg' : commutatorLog D = commutatorLog F := by
    unfold commutatorLog
    rw [← hcomm, ← Nat.card_congr (e.subgroupMap ⁅F, ⊤⁆).toEquiv]
  have hz' : centralizerLog D = centralizerLog F := by
    unfold centralizerLog
    rw [← hcent, ← Nat.card_congr (e.subgroupMap (Subgroup.centralizer (F : Set Q))).toEquiv]
  exact ⟨D, hF.map _ e.surjective, by rw [hg', hz']; exact hg, hz'.trans_le hz⟩

/-- A bound on the product of the derived and center orders gives the coefficient-one
logarithm bound with the whole group as witness. -/
theorem commutatorLog_top_add_centralizerLog_top_le_of_card_mul_le
    {Q : Type*} [Group Q] [Finite Q] {b c : ℕ}
    (hprod : Nat.card (commutator Q) * Nat.card (Subgroup.center Q) ≤ 2 ^ b)
    (hcenter : Nat.card (Subgroup.center Q) ≤ 2 ^ c) :
    commutatorLog (⊤ : Subgroup Q) + centralizerLog (⊤ : Subgroup Q) ≤ (b : ℝ) ∧
      centralizerLog (⊤ : Subgroup Q) ≤ (c : ℝ) := by
  constructor
  · have hg : 0 < (Nat.card (commutator Q) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have hz : 0 < (Nat.card (Subgroup.center Q) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    rw [commutatorLog_top, centralizerLog_top, ← Real.logb_mul hg.ne' hz.ne',
      Real.logb_le_iff_le_rpow one_lt_two (mul_pos hg hz), Real.rpow_natCast]
    exact_mod_cast hprod
  · apply (centralizerLog_le_iff _ _).mpr
    rwa [Subgroup.coe_top, Subgroup.centralizer_univ]

private theorem pow_mul_card_commutator_of_abelianization
    {Q H : Type*} [Group Q] [Group H] [Finite Q] [Finite H]
    (f : Q →* H) (hf : Function.Surjective f) {k r : ℕ}
    (hQ : Nat.card (Abelianization Q) = 2 ^ (k + r))
    (hH : Nat.card (Abelianization H) = 2 ^ r) :
    2 ^ k * Nat.card (commutator Q) = Nat.card f.ker * Nat.card (commutator H) := by
  have hQcard := (commutator Q).index_mul_card
  have hHcard := (commutator H).index_mul_card
  change Nat.card (Abelianization Q) * Nat.card (commutator Q) = Nat.card Q at hQcard
  change Nat.card (Abelianization H) * Nat.card (commutator H) = Nat.card H at hHcard
  rw [hQ, pow_add] at hQcard
  rw [hH] at hHcard
  have hcard := Subgroup.card_ker_mul_card_of_surjective hf
  rw [← hHcard, ← hQcard] at hcard
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2))
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hcard.symm

private theorem card_center_le_mul_pow_of_elementary_kernel
    {G C H : Type*} [Group G] [Group C] [Group H] [Finite G] [Finite H]
    (β : G →* C) (hsq : ∀ x ∈ β.ker, x ^ 2 = 1)
    (N : Subgroup G) [N.Normal] (f : (G ⧸ N) →* H) (hf : Function.Surjective f)
    (hker : f.ker = β.ker.map (QuotientGroup.mk' N)) {d : ℕ}
    (hd : ∀ M : Subgroup G, M.Normal → M ≤ β.ker → normalGenerationNumber M ≤ d) :
    Nat.card (Subgroup.center (G ⧸ N)) ≤ Nat.card (Subgroup.center H) * 2 ^ d := by
  let q := QuotientGroup.mk' N
  let Z := Subgroup.center (G ⧸ N)
  let L := f.ker ⊓ Z
  let M := β.ker ⊓ Z.comap q
  have hM : M.Normal := inferInstance
  have hL : M.map q = L := by
    ext z
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact ⟨hker.symm ▸ Subgroup.mem_map_of_mem _ hm.1, hm.2⟩
    · rintro ⟨hz, hZ⟩
      obtain ⟨m, hm, rfl⟩ := hker ▸ hz
      exact ⟨m, ⟨hm, hZ⟩, rfl⟩
  have hLcentral : L ≤ Z := inf_le_right
  let : L.Normal := Subgroup.normal_of_le_center hLcentral
  have hD : relativeBurnsideDenominator L = ⊥ := by
    apply eq_bot_iff.mpr
    apply Subgroup.normalClosure_le_normal
    rintro _ (⟨⟨g, l⟩, rfl⟩ | ⟨l, rfl⟩)
    · apply Subgroup.mem_bot.mpr
      exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp l.property.2 g)
    · apply Subgroup.mem_bot.mpr
      have hl : l.val ∈ M.map q := hL.symm ▸ l.property
      obtain ⟨m, hm, he⟩ := hl
      change l.val ^ 2 = 1
      rw [← he, ← map_pow, hsq m hm.1, map_one]
  have hsize := relativeBurnside_relIndex_le_pow_normalGen L
  rw [hD, Subgroup.relIndex_bot_left] at hsize
  have hrank := normalGenerationNumber_map_le q (QuotientGroup.mk'_surjective N) M
  rw [hL] at hrank
  have hLsize : Nat.card L ≤ 2 ^ d :=
    hsize.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (hrank.trans (hd M hM inf_le_left)))
  have hZsize := f.ker.relIndex_mul_card Z
  rw [Subgroup.relIndex_ker] at hZsize
  have hZimage : Z.map f ≤ Subgroup.center H := Subgroup.map_center_le_center hf
  rw [← hZsize]
  exact Nat.mul_le_mul (Subgroup.card_le_of_le hZimage) hLsize

/-- For a quotient of a finite group, an elementary abelian kernel of exponent
dividing two and the bounds on the abelianizations, kernel, centre and derived
subgroup give the coefficient-one bound with limits sixteen and eight. -/
theorem quotientLogBound_of_abelianization_card
    {G C H : Type*} [Group G] [Group C] [Group H] [Finite G] [Finite H]
    (β : G →* C) (hsq : ∀ x ∈ β.ker, x ^ 2 = 1)
    (N : Subgroup G) [N.Normal] (f : (G ⧸ N) →* H) (hf : Function.Surjective f)
    (hker : f.ker = β.ker.map (QuotientGroup.mk' N)) {k r d w t : ℕ}
    (hQ : Nat.card (Abelianization (G ⧸ N)) = 2 ^ (k + r))
    (hH : Nat.card (Abelianization H) = 2 ^ r)
    (hd : ∀ M : Subgroup G, M.Normal → M ≤ β.ker → normalGenerationNumber M ≤ d)
    (hw : Nat.card f.ker ≤ 2 ^ w) (ht : Nat.card (commutator H) * Nat.card (Subgroup.center H) ≤ 2 ^ t)
    (hsum : d + w + t ≤ k + 16) (hz : Nat.card (Subgroup.center (G ⧸ N)) ≤ 256) :
    HasQuotientLogBound (G ⧸ N) 1 16 8 := by
  have hderived := pow_mul_card_commutator_of_abelianization f hf hQ hH
  have hcenter := card_center_le_mul_pow_of_elementary_kernel β hsq N f hf hker hd
  have hprod :
      Nat.card (commutator (G ⧸ N)) * Nat.card (Subgroup.center (G ⧸ N)) ≤ 2 ^ 16 := by
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ k) _ (Nat.pow_pos (by decide))
    calc
      _ = (2 ^ k * Nat.card (commutator (G ⧸ N))) * Nat.card (Subgroup.center (G ⧸ N)) := by ac_rfl
      _ ≤ (2 ^ w * Nat.card (commutator H)) * (Nat.card (Subgroup.center H) * 2 ^ d) := by
        rw [hderived]
        exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hw) hcenter
      _ = (Nat.card (commutator H) * Nat.card (Subgroup.center H)) * 2 ^ d * 2 ^ w := by ac_rfl
      _ ≤ 2 ^ (d + w + t) := by
        rw [pow_add, pow_add]
        simpa only [mul_assoc, mul_left_comm, mul_comm] using
          (Nat.mul_le_mul_right (2 ^ w) (Nat.mul_le_mul_right (2 ^ d) ht))
      _ ≤ _ := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) hsum
  obtain ⟨hg, hzc⟩ :=
    commutatorLog_top_add_centralizerLog_top_le_of_card_mul_le (b := 16) (c := 8) hprod hz
  exact ⟨⊤, inferInstance, by simpa using hg, by simpa using hzc⟩

end Erdos1162
