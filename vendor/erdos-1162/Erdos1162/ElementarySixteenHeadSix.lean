module

public import Erdos1162.DegreeLayers
public import Erdos1162.ElementarySixteenCoordinates
public import Erdos1162.ElementarySixteenMoment
public import Mathlib.Data.Fintype.Powerset

/-!
# Head ranks five and six in the regular sixteen-point binary module

A translation-stable subspace `B` of the regular sixteen-point binary module with head rank at least
five lies in the second augmentation layer (`le_second_of_head_five`), which has dimension eleven
(`finrank_second`). At head rank six, `eq_second_and_augmentation_eq_third` identifies `B` with the
second layer and `augmentation B` with the third, so `B` has dimension eleven.
-/

@[expose] public section

/-! A stable subspace of the regular sixteen-point module with head rank
at least five lies in the second augmentation layer. At rank six, the
subspace and its augmentation are exactly the second and third layers. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace Erdos1162.ElementarySixteenHeadSix

open ElementarySixteenCoordinates AlgebraicNormalForm
open ElementarySixteenMoment (Stable augmentation second third total linear coord quadratic)

local instance : Fintype (BitVec 4) :=
  Fintype.ofEquiv (Fin (2 ^ 4)) BitVec.equivFin.toEquiv.symm

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem face_injective_check : ∀ a b : Fin 16, face a = face b → a = b := by
  decide +kernel

private def faceEquiv : Fin 16 ≃ Finset (Fin 4) :=
  Equiv.ofBijective face ((Fintype.bijective_iff_injective_and_card face).mpr
    ⟨fun _ _ => face_injective_check _ _, by simp [Fintype.card_finset, Fintype.card_fin]⟩)

private theorem face_order : ∀ a b : Fin 16, a < b → (face b).card ≤ (face a).card := by
  decide +kernel

private theorem face_insertBit : ∀ (a : Fin 16) (i : Fin 4),
    face (insertBit i a) = insert i (face a) := by
  decide +kernel

private theorem erase_insertBit : ∀ (a : Fin 16) (i : Fin 4), i ∉ face a →
    eraseBit i (insertBit i a) = a := by
  decide +kernel

private theorem eraseBit_order : ∀ (a b : Fin 16) (i : Fin 4),
    i ∉ face a → i ∈ face b → insertBit i a < b → a < eraseBit i b := by
  decide +kernel

private theorem hasLeading_displacement {v : Vector} {a : Fin 16} {i : Fin 4}
    (hv : IsLeadingCoordinate C v a) (hi : i ∉ face a) :
    IsLeadingCoordinate C (displacement (unitBit i) v) (insertBit i a) := by
  constructor
  · rw [C_displacement_unit, ite_eq_left (by simp [face_insertBit]), erase_insertBit a i hi]
    exact hv.1
  · intro b hab
    rw [C_displacement_unit]
    split
    · rename_i hib
      exact hv.2 (eraseBit_order a b i hi hib hab)
    · rfl

private theorem augmentation_le {B : Submodule (ZMod 2) Vector} (hB : Stable B) :
    augmentation B ≤ B := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨g, v⟩, rfl⟩
  exact B.add_mem (hB g v.val v.property) v.property

private theorem insertBit_mem_augmentation_labels {B : Submodule (ZMod 2) Vector}
    {a : Fin 16} {i : Fin 4} (ha : a ∈ leadingSet C B) (hi : i ∉ face a) :
    insertBit i a ∈ leadingSet C (augmentation B) := by
  obtain ⟨v, hv, hlead⟩ := mem_leadingSet.mp ha
  apply mem_leadingSet.mpr
  exact ⟨displacement (unitBit i) v, Submodule.subset_span ⟨(unitBit i, ⟨v, hv⟩), rfl⟩,
    hasLeading_displacement hlead hi⟩

private theorem ssubset_mem_augmentation_labels {B : Submodule (ZMod 2) Vector}
    (hB : Stable B) (a b : Fin 16) (hab : face a ⊂ face b)
    (ha : a ∈ leadingSet C B) : b ∈ leadingSet C (augmentation B) := by
  suffices h : ∀ n (c : Fin 16), n = (face b).card - (face c).card →
      face c ⊂ face b → c ∈ leadingSet C B → b ∈ leadingSet C (augmentation B) by
    exact h _ a rfl hab ha
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro c hn hcb hc
    have hcard := Finset.card_lt_card hcb
    obtain ⟨i, hib, hic⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    let d := insertBit i c
    have hdface : face d = insert i (face c) := face_insertBit c i
    have hdb : face d ⊆ face b := by
      rw [hdface]
      exact Finset.insert_subset hib (Finset.ssubset_iff_subset_ne.mp hcb).1
    have hd := insertBit_mem_augmentation_labels hc hic
    by_cases heq : face d = face b
    · exact faceEquiv.injective heq ▸ hd
    · have hdcard : (face d).card = (face c).card + 1 := by
        rw [hdface, Finset.card_insert_of_notMem hic]
      apply ih ((face b).card - (face d).card) (by omega) d rfl
        (Finset.ssubset_iff_subset_ne.mpr ⟨hdb, heq⟩)
      exact leadingSet_mono (C := C) (augmentation_le hB) hd

private theorem C_eq_total (v : Vector) {a : Fin 16} (ha : face a = ∅) : C v a = total v := by
  simp [C_apply, ha, total]

private theorem C_eq_linear (v : Vector) {a : Fin 16} {i : Fin 4} (ha : face a = {i}) :
    C v a = linear v i := by
  rw [C_apply, linear, ha]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Finset.singleton_subset_iff, bitSupport, Finset.mem_filter, Finset.mem_univ,
    true_and, coord]
  cases x.getLsbD i.val <;> simp

private theorem C_eq_quadratic (v : Vector) {a : Fin 16} {i j : Fin 4} (ha : face a = {i, j}) :
    C v a = quadratic v i j := by
  rw [C_apply, quadratic, ha]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, bitSupport,
    Finset.mem_filter, Finset.mem_univ, true_and, coord]
  cases x.getLsbD i.val <;> cases x.getLsbD j.val <;> simp

private theorem degreeTwo_eq_second : degreeLayer C face 2 = second := by
  ext v
  rw [mem_degreeLayer, ElementarySixteenMoment.mem_second]
  constructor
  · intro hv
    refine ⟨?_, fun i => ?_⟩
    · let a := faceEquiv.symm ∅
      have ha : face a = ∅ := faceEquiv.apply_symm_apply _
      exact (C_eq_total v ha).symm.trans (hv a (by simp [ha]))
    · let a := faceEquiv.symm {i}
      have ha : face a = {i} := faceEquiv.apply_symm_apply _
      exact (C_eq_linear v ha).symm.trans (hv a (by simp [ha]))
  · rintro ⟨ht, hl⟩ a ha
    have hcases : (face a).card = 0 ∨ (face a).card = 1 := by omega
    rcases hcases with hzero | hone
    · exact (C_eq_total v (Finset.card_eq_zero.mp hzero)).trans ht
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hone
      exact (C_eq_linear v hi).trans (hl i)

private theorem degreeThree_eq_third : degreeLayer C face 3 = third := by
  ext v
  rw [mem_degreeLayer, ElementarySixteenMoment.mem_third, ← degreeTwo_eq_second, mem_degreeLayer]
  constructor
  · intro hv
    refine ⟨fun a ha => hv a (by omega), fun i j => ?_⟩
    let a := faceEquiv.symm {i, j}
    have ha : face a = {i, j} := faceEquiv.apply_symm_apply _
    exact (C_eq_quadratic v ha).symm.trans (hv a (by
      rw [ha]
      exact Finset.card_le_two.trans_lt (by decide)))
  · rintro ⟨hv, hq⟩ a ha
    by_cases ht : (face a).card < 2
    · exact hv a ht
    · obtain ⟨i, j, _, hij⟩ := Finset.card_eq_two.mp (by omega : (face a).card = 2)
      exact (C_eq_quadratic v hij).trans (hq i j)

/-- Head rank at least five forces the constant and linear moments to vanish. -/
theorem le_second_of_head_five
    (B : Submodule (ZMod 2) Vector) (hB : Stable B)
    (hcard : 32 * Nat.card (augmentation B) ≤ Nat.card B) : B ≤ second := by
  rw [← degreeTwo_eq_second]
  exact le_degreeLayer_two_of_mul_card_le (C := C) (φ := ⇑faceEquiv) C_injective
    faceEquiv.injective (fun a b hab => hab.eq_or_lt.elim (fun h => h ▸ le_rfl) (face_order a b))
    (augmentation_le hB) (ssubset_mem_augmentation_labels hB) hcard

/-- There are eleven free coordinates after removing degree zero and one. -/
theorem finrank_second : Module.finrank (ZMod 2) second = 11 := by
  have hsurj : Function.Surjective C := C_injective.surjective_of_finite
    (Equiv.arrowCongr BitVec.equivFin.toEquiv (Equiv.refl (ZMod 2)))
  let A := Finset.univ.filter (fun a : Fin 16 => 2 ≤ (face a).card)
  have hcard : A.card = 11 := by decide +kernel
  have hlabels : leadingSet C second = A := by
    ext a
    rw [mem_leadingSet, ← degreeTwo_eq_second]
    change (∃ v ∈ degreeLayer C face 2, IsLeadingCoordinate C v a) ↔ a ∈ A
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, hl⟩
      exact le_of_not_gt (fun h => hl.1 (mem_degreeLayer.mp hv a h))
    · intro ha
      obtain ⟨v, hv⟩ := hsurj (Pi.single a 1)
      refine ⟨v, mem_degreeLayer.mpr ?_, ?_⟩
      · intro b hb
        have hne : b ≠ a := fun h => (not_lt_of_ge ha) (h ▸ hb)
        simpa only [Pi.single_eq_of_ne hne] using congrFun hv b
      · constructor
        · rw [hv, Pi.single_eq_same]
          exact one_ne_zero
        · intro b hab
          rw [hv, Pi.single_eq_of_ne hab.ne']
  rwa [← card_leadingSet C_injective, hlabels]

/-- The dimension of a stable regular subspace of head rank at least five is at most eleven. -/
theorem finrank_le_eleven_of_head_five
    (B : Submodule (ZMod 2) Vector) (hB : Stable B)
    (hcard : 32 * Nat.card (augmentation B) ≤ Nat.card B) :
    Module.finrank (ZMod 2) B ≤ 11 :=
  (Submodule.finrank_mono (le_second_of_head_five B hB hcard)).trans_eq finrank_second

/-- A stable regular module of head index 64 and its augmentation are the
literal spaces cut out by the first and second moments. -/
theorem eq_second_and_augmentation_eq_third
    (B : Submodule (ZMod 2) Vector) (hB : Stable B)
    (hcard : Nat.card B = 64 * Nat.card (augmentation B)) :
    B = second ∧ augmentation B = third := by
  have hraise (a b : Fin 16) : faceEquiv a ⊂ faceEquiv b → a ∈ leadingSet C B →
      b ∈ leadingSet C (augmentation B) := ssubset_mem_augmentation_labels hB a b
  obtain ⟨hsecond, hthird⟩ := eq_degreeLayer_two_and_degreeLayer_three_le_of_card_eq_mul
    (C := C) (φ := ⇑faceEquiv) C_injective faceEquiv.injective
    (fun a b hab => hab.eq_or_lt.elim (fun h => h ▸ le_rfl) (face_order a b))
    (augmentation_le hB) hraise hcard
  change B = degreeLayer C face 2 at hsecond
  change degreeLayer C face 3 ≤ augmentation B at hthird
  rw [degreeTwo_eq_second] at hsecond
  rw [degreeThree_eq_third] at hthird
  refine ⟨hsecond, le_antisymm ?_ hthird⟩
  rw [hsecond]
  exact ElementarySixteenMoment.augmentation_second_le_third

/-- Head rank six gives the full eleven-dimensional second augmentation layer. -/
theorem finrank_eq_eleven_of_head_six
    (B : Submodule (ZMod 2) Vector) (hB : Stable B)
    (hcard : Nat.card B = 64 * Nat.card (augmentation B)) :
    Module.finrank (ZMod 2) B = 11 :=
  (eq_second_and_augmentation_eq_third B hB hcard).1.symm ▸ finrank_second

end Erdos1162.ElementarySixteenHeadSix
