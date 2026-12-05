module

public import Erdos1162.BochertMotion
import all Erdos1162.BochertMotion

/-!
# Incidence of four-point involution supports in degree nine

`no_support_four_involution_of_pairing_bounds` shows that a transitive subgroup of `S₉` contains no
involution moving exactly four points, provided the supports of any two such involutions never meet
in one or three points. The conjugates of a four-point support cannot all have pairwise even
intersection.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Finset MulAction

namespace Erdos1162

/-- The conjugates of a four-point support in a transitive degree-nine action
cannot all have pairwise even intersection. -/
theorem no_support_four_involution_of_pairing_bounds
    (M : Subgroup (Perm (Fin 9))) [IsPretransitive M (Fin 9)]
    (hpair : ∀ p q : Perm (Fin 9), p ∈ M → q ∈ M → p ^ 2 = 1 → q ^ 2 = 1 →
      p.support.card = 4 → q.support.card = 4 →
      (p.support ∩ q.support).card ≠ 1 ∧ (p.support ∩ q.support).card ≠ 3) :
    ∀ p ∈ M, p ^ 2 = 1 → p.support.card ≠ 4 := by
  classical
  let : Fintype M := Fintype.ofFinite M
  intro p hp hp₂ hp₄
  let A := p.support
  have hA : A.card = 4 := hp₄
  let t (g : M) : Perm (Fin 9) := g.val * p * g.val⁻¹
  have htmem (g : M) : t g ∈ M := M.mul_mem (M.mul_mem g.property hp) (M.inv_mem g.property)
  have htmap (g : M) : (t g).support = A.map g.val.toEmbedding := Perm.support_conj
  have ht₄ (g : M) : (t g).support.card = 4 := by
    rw [htmap, card_map, hA]
  have ht₂ (g : M) : t g ^ 2 = 1 := by
    change ((MulAut.conj g.val) p) ^ 2 = 1
    rw [← map_pow, hp₂, map_one]
  let cost (g : M) := (A.filter fun a => g • a ∈ A).card
  have hcost (g : M) : cost g = (A ∩ (t g).support).card := by
    rw [htmap, inter_comm, ← filter_mem_eq_inter, filter_map, card_map]
    rfl
  let k := Nat.card (stabilizer M (0 : Fin 9))
  have hk : 0 < k := Nat.card_pos
  have hcard (a : Fin 9) :
      (univ.filter fun g : M => g • a ∈ A).card = A.card * k := by
    obtain ⟨g, hg⟩ := exists_smul_eq M a (0 : Fin 9)
    rw [bochert_image_card a A, Nat.card_congr (stabilizerEquivStabilizer hg.symm).toEquiv]
  have hsum : ∑ g : M, cost g = 16 * k := by
    calc
      ∑ g : M, cost g = ∑ g : M, ∑ a ∈ A, if g • a ∈ A then 1 else 0 := by
        simp only [cost, sum_boole, Nat.cast_id]
      _ = ∑ a ∈ A, ∑ g : M, if g • a ∈ A then 1 else 0 := sum_comm
      _ = _ := by
        simp_rw [sum_boole, hcard]
        simp [hA, ← Nat.mul_assoc]
  have hM : Fintype.card M = 9 * k := by
    have h := (stabilizer M (0 : Fin 9)).card_mul_index
    rw [index_stabilizer_of_transitive, Nat.card_fin,
      Nat.card_eq_fintype_card (α := M)] at h
    simpa only [k, Nat.mul_comm] using h.symm
  obtain ⟨g, hg⟩ : ∃ g : M, cost g ≤ 1 := by
    by_contra! h
    have hl : 2 * Fintype.card M ≤ ∑ g : M, cost g := by
      calc
        _ = ∑ _ : M, 2 := by simp [Nat.mul_comm]
        _ ≤ _ := sum_le_sum fun g _ => h g
    rw [hsum, hM] at hl
    omega
  let B := (t g).support
  have hABcard : (A ∩ B).card = 0 := by
    have hne := (hpair p (t g) hp (htmem g) hp₂ (ht₂ g) hp₄ (ht₄ g)).1
    rw [hcost] at hg
    change (A ∩ B).card ≠ 1 at hne
    change (A ∩ B).card ≤ 1 at hg
    omega
  have hAB : Disjoint A B := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hABcard)
  have hB : B.card = 4 := ht₄ g
  have hUnion : (A ∪ B).card = 8 := by rw [card_union_of_disjoint hAB, hA, hB]
  obtain ⟨r, hr⟩ : ∃ r : Fin 9, r ∉ A ∪ B := by
    by_contra! h
    have hc : A ∪ B = univ := eq_univ_of_forall h
    rw [hc, card_univ, Fintype.card_fin] at hUnion
    omega
  have hCover : insert r (A ∪ B) = univ := by
    apply eq_univ_of_card
    rw [card_insert_of_notMem hr, hUnion, Fintype.card_fin]
  obtain ⟨a, ha⟩ : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨h, hh⟩ := exists_smul_eq M a r
  let C := (t h).support
  have hrC : r ∈ C := by
    change r ∈ (t h).support
    rw [htmap]
    exact mem_map.mpr ⟨a, ha, hh⟩
  have hDecomp : (A ∩ C) ∪ (B ∩ C) = C.erase r := by
    ext x
    rw [mem_union, mem_inter, mem_inter, mem_erase]
    constructor
    · rintro (⟨hxA, hxC⟩ | ⟨hxB, hxC⟩)
      · exact ⟨fun hx => hr (mem_union.mpr (Or.inl (hx ▸ hxA))), hxC⟩
      · exact ⟨fun hx => hr (mem_union.mpr (Or.inr (hx ▸ hxB))), hxC⟩
    · rintro ⟨hx, hxC⟩
      have hmem : x ∈ insert r (A ∪ B) := by
        rw [hCover]
        exact mem_univ x
      obtain hxr | hxAB := mem_insert.mp hmem
      · exact (hx hxr).elim
      · exact (mem_union.mp hxAB).imp (fun hxA => ⟨hxA, hxC⟩) (fun hxB => ⟨hxB, hxC⟩)
  have hDisj : Disjoint (A ∩ C) (B ∩ C) :=
    hAB.mono inter_subset_left inter_subset_left
  have hC : C.card = 4 := ht₄ h
  have hAdd : (A ∩ C).card + (B ∩ C).card = 3 := by
    rw [← card_union_of_disjoint hDisj, hDecomp, card_erase_of_mem hrC, hC]
  obtain ⟨hAC₁, hAC₃⟩ : (A ∩ C).card ≠ 1 ∧ (A ∩ C).card ≠ 3 :=
    hpair p (t h) hp (htmem h) hp₂ (ht₂ h) hp₄ (ht₄ h)
  obtain ⟨hBC₁, hBC₃⟩ : (B ∩ C).card ≠ 1 ∧ (B ∩ C).card ≠ 3 :=
    hpair (t g) (t h) (htmem g) (htmem h) (ht₂ g) (ht₂ h) (ht₄ g) (ht₄ h)
  omega

/--
info: 'Erdos1162.no_support_four_involution_of_pairing_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms no_support_four_involution_of_pairing_bounds

end Erdos1162
