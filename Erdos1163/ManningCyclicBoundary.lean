module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Algebra.Field.ZMod

/-!
# Cyclic boundary lemma for Manning's support argument

In `ZMod p` for a prime `p > 2`, let `A` be nonempty and disjoint from `F`, with some point outside
`A ∪ F`, and let `D` be a symmetric set containing all nonzero differences of points of `F`. If
`a + k ∈ A ∪ F` for all `a ∈ A` and `k ∈ D`, then every element of `D` is zero
(`manning_cyclic_boundary`). The proof compares sumset sizes after adding the signed shifts
`{0, k, -k}`.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace Erdos1163

private theorem add_signed_shift_subset {p : ℕ} {A U : Finset (ZMod p)} {k : ZMod p}
    (hzero : A ⊆ U) (hpos : ∀ a ∈ A, a + k ∈ U) (hneg : ∀ a ∈ A, a + -k ∈ U) :
    A + ({0, k, -k} : Finset (ZMod p)) ⊆ U := by
  intro x hx
  obtain ⟨a, ha, t, ht, rfl⟩ := Finset.mem_add.mp hx
  rcases (show t = 0 ∨ t = k ∨ t = -k by simpa using ht) with rfl | rfl | rfl
  · simpa only [add_zero] using hzero ha
  · exact hpos a ha
  · exact hneg a ha

private theorem card_add_signed_shift {p : ℕ} (hp : p.Prime) (hp₂ : 2 < p)
    {A : Finset (ZMod p)} (hA : A.Nonempty) {k : ZMod p} (hk : k ≠ 0)
    (hsmall : (A + ({0, k, -k} : Finset (ZMod p))).card < p) :
    A.card + 2 ≤ (A + ({0, k, -k} : Finset (ZMod p))).card := by
  let : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro he
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hp₂) ((ZMod.natCast_eq_zero_iff 2 p).mp he)
  have hn : k ≠ -k := by
    intro he
    have ha : k + k = 0 := (congrArg (k + ·) he).trans (add_neg_cancel k)
    have hm : (2 : ZMod p) * k = 0 := by rwa [two_mul]
    exact hk ((mul_eq_zero.mp hm).resolve_left htwo)
  have hcard : ({0, k, -k} : Finset (ZMod p)).card = 3 := by
    simp [card_insert_of_notMem, hk, Ne.symm hk, hn]
  have h := ZMod.cauchy_davenport hp hA (show ({0, k, -k} : Finset (ZMod p)).Nonempty from
    ⟨0, by simp⟩)
  rw [hcard] at h
  omega

/-- A symmetric family of shifts containing all nonzero differences of fresh
points must be trivial if it keeps every old point inside the old and fresh
sets and those sets omit another point. -/
theorem manning_cyclic_boundary {p : ℕ} (hp : p.Prime) (hp₂ : 2 < p)
    {A F : Finset (ZMod p)} {D : Set (ZMod p)} (hA : A.Nonempty) (hAF : Disjoint A F)
    (hproper : ∃ b, b ∉ A ∪ F) (hneg : ∀ k ∈ D, -k ∈ D)
    (hdiff : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → x - y ∈ D)
    (hmove : ∀ a ∈ A, ∀ k ∈ D, a + k ∈ A ∪ F) : ∀ k ∈ D, k = 0 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hApos := card_pos.mpr hA
  have hproperCard : (A ∪ F).card < p := by
    obtain ⟨b, hb⟩ := hproper
    have hne : A ∪ F ≠ univ := fun h => hb (by simp [h])
    simpa only [card_univ, ZMod.card] using card_lt_card (ssubset_univ_iff.mpr hne)
  have hunion := card_union_le A F
  have hFle : F.card ≤ 2 := by
    by_contra! hF
    have hFne : F.Nonempty := card_pos.mp (by omega)
    have hDne : (F + -F).Nonempty := by
      obtain ⟨x, hx⟩ := hFne
      exact ⟨x + -x, Finset.mem_add.mpr ⟨x, hx, -x, by simpa using hx, rfl⟩⟩
    have hsub : A + (F + -F) ⊆ A ∪ F := by
      intro z hz
      obtain ⟨a, ha, t, ht, rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp ht
      have hy' : -y ∈ F := by simpa using hy
      by_cases he : x = -y
      · simp [he, ha]
      · have h := hmove a ha (x - -y) (hdiff x hx (-y) hy' he)
        simpa only [sub_neg_eq_add] using h
    have hsum := (ZMod.cauchy_davenport hp hA hDne).trans (card_le_card hsub)
    have hDlt : (F + -F).card < p := by omega
    have hd := ZMod.cauchy_davenport hp hFne (show (-F).Nonempty from by simpa using hFne)
    rw [Finset.card_neg] at hd
    omega
  have hshift {k : ZMod p} (hk : k ∈ D) : A + ({0, k, -k} : Finset (ZMod p)) ⊆ A ∪ F :=
    add_signed_shift_subset (fun _ ha => mem_union_left F ha)
      (fun a ha => hmove a ha k hk) (fun a ha => hmove a ha (-k) (hneg k hk))
  intro k hk
  by_contra hk₀
  have hsum := card_add_signed_shift hp hp₂ hA hk₀ ((card_le_card (hshift hk)).trans_lt hproperCard)
  have hle := hsum.trans (card_le_card (hshift hk))
  have hFcard : F.card = 2 := by omega
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hFcard
  have hxA : x ∉ A := fun hx => (Finset.disjoint_left.mp hAF) hx (by simp)
  have hyA : y ∉ A := fun hy => (Finset.disjoint_left.mp hAF) hy (by simp)
  let t := y - x
  have ht : t ∈ D := hdiff y (by simp) x (by simp) hxy.symm
  have ht₀ : t ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hsum' := card_add_signed_shift hp hp₂ hA ht₀ ((card_le_card (hshift ht)).trans_lt hproperCard)
  have heq : A + ({0, t, -t} : Finset (ZMod p)) = A ∪ {x, y} :=
    eq_of_subset_of_card_le (hshift ht) (by omega)
  have hx : x ∈ A + ({0, t, -t} : Finset (ZMod p)) := by simp [heq]
  have hxy' : x + t = y := by dsimp [t]; rw [add_comm x, sub_add_cancel]
  have hxneg : x + -t ∈ A := by
    obtain ⟨a, ha, u, hu, he⟩ := Finset.mem_add.mp hx
    rcases (show u = 0 ∨ u = t ∨ u = -t by simpa using hu) with rfl | rfl | rfl
    · have hax : a = x := by simpa only [add_zero] using he
      exact (hxA (hax ▸ ha)).elim
    · rwa [← he, add_assoc, add_neg_cancel, add_zero]
    · have hay : a = y := by rw [← hxy', ← he, add_assoc, neg_add_cancel, add_zero]
      exact (hyA (hay ▸ ha)).elim
  have hins : insert x A + ({0, t, -t} : Finset (ZMod p)) ⊆ A ∪ {x, y} := by
    apply add_signed_shift_subset
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · simp
      · exact mem_union_left _ ha
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · simp [hxy']
      · exact hmove a ha t ht
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact mem_union_left _ hxneg
      · exact hmove a ha (-t) (hneg t ht)
  have h := card_add_signed_shift hp hp₂ (show (insert x A).Nonempty from ⟨x, by simp⟩) ht₀
    ((card_le_card hins).trans_lt hproperCard)
  rw [card_insert_of_notMem hxA] at h
  have := h.trans (card_le_card hins)
  omega

end Erdos1163

/-- info: 'Erdos1163.manning_cyclic_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.manning_cyclic_boundary
