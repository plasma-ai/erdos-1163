module

public import Erdos1162.ElementaryEightCarry
public import Erdos1162.ElementaryEightAugmentation

/-!
# Augmentations of the head-three rows 27 and 45

In the regular eight-label table, rows 45 and 27 represent `J` and `J²`, the first two powers of the
augmentation ideal. If the row represents `B` with `|B| = 8 |augmentation B|`, its augmentation is
`J²` for row 45 and `J³` for row 27. For three independent directions whose three lift squares lie
in `B`, the first square lies in `augmentation B` if both mixed residues involving its lift lie
there (`square_mem_augmentation_of_head_three_row`).
-/

@[expose] public section

namespace Erdos1162.ElementaryEightModule

open scoped BigOperators
open ElementaryEightCarry

local instance (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2 ^ n)) BitVec.equivFin.toEquiv.symm

private def jMask : Mask :=
  68033174967769840440887906939858451149105560803546820641877549596291376780905

private def j2Mask : Mask :=
  57897811465722901857340599372141125877898447968637535478756498579041934147585

private def j3Mask : Mask := singletonMask 0 ||| singletonMask 255

private theorem row45_mask : (regularRows 45).mask = jMask := by decide +kernel

private theorem row27_mask : (regularRows 27).mask = j2Mask := by decide +kernel

set_option maxRecDepth 10000 in
private theorem jMask_characterization : ∀ w : Word, maskHas jMask w ↔ inJ (decode w) := by
  unfold inJ
  decide +kernel

set_option maxRecDepth 10000 in
private theorem j2Mask_characterization : ∀ w : Word, maskHas j2Mask w ↔ inJ2 (decode w) := by
  unfold inJ2 inJ
  decide +kernel

set_option maxRecDepth 10000 in
private theorem j3Mask_characterization : ∀ w : Word, maskHas j3Mask w ↔ inJ3 (decode w) := by
  unfold inJ3 inJ2 inJ
  decide +kernel

private theorem jMask_card : (maskFinset jMask).card = 128 := by decide +kernel

private theorem j2Mask_card : (maskFinset j2Mask).card = 16 := by decide +kernel

private theorem j3Mask_card : (maskFinset j3Mask).card = 2 := by decide +kernel

private def weighted (w : V) : V →ₗ[K] K where
  toFun v := ∑ x : BitVec 3, w x * v x
  map_add' v u := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring

private def moments2 : Submodule K V :=
  (weighted 1).ker ⊓ ⨅ i : Fin 3, (weighted fun x => coord x i).ker

private def moments3 : Submodule K V :=
  moments2 ⊓ ⨅ i : Fin 3, ⨅ j : Fin 3, (weighted fun x => coord x i * coord x j).ker

private theorem mem_moments2 (v : V) : v ∈ moments2 ↔ inJ2 v := by
  simp only [moments2, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, inJ2, inJ,
    parity, first, weighted, LinearMap.coe_mk, AddHom.coe_mk, Pi.one_apply, one_mul]

private theorem mem_moments3 (v : V) : v ∈ moments3 ↔ inJ3 v := by
  simp only [moments3, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, mem_moments2,
    inJ3, second, weighted, LinearMap.coe_mk, AddHom.coe_mk]

private theorem augmentation_eq_of_le_card (B D : Submodule K V) (h : augmentation B ≤ D)
    (hc : Nat.card D ≤ Nat.card (augmentation B)) : augmentation B = D := by
  let : Finite V := Finite.of_injective encode (Function.LeftInverse.injective decode_encode)
  exact SetLike.coe_injective (Set.Finite.eq_of_subset_of_card_le (Set.toFinite (↑D : Set V)) h hc)

private theorem mem_iff_of_mask_characterization (B : Submodule K V) {m : Mask} {P : V → Prop}
    (hB : ∀ w, maskHas m w ↔ decode w ∈ B) (hP : ∀ w, maskHas m w ↔ P (decode w))
    (v : V) : v ∈ B ↔ P v := by
  simpa only [decode_encode] using ((hB (encode v)).symm.trans (hP (encode v)))

private theorem row45_augmentation (B : Submodule K V)
    (hB : ∀ w, maskHas (regularRows 45).mask w ↔ decode w ∈ B)
    (hhead : Nat.card B = 8 * Nat.card (augmentation B)) (v : V) :
    v ∈ augmentation B ↔ inJ2 v := by
  rw [row45_mask] at hB
  have hj : ∀ v, v ∈ B ↔ inJ v := mem_iff_of_mask_characterization B hB jMask_characterization
  have hle : augmentation B ≤ moments2 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,u⟩,rfl⟩
    change delta a u.val ∈ moments2
    apply (mem_moments2 _).mpr
    have hp := (hj _).mp u.property
    exact ⟨parity_delta _ _, fun i => by rw [first_delta, hp, mul_zero]⟩
  have hcB := card_mask_matches hB
  rw [jMask_card] at hcB
  have hcD := card_mask_matches (fun w => (j2Mask_characterization w).trans (mem_moments2 _).symm)
  rw [j2Mask_card] at hcD
  have he := augmentation_eq_of_le_card B moments2 hle (by omega)
  rw [he, mem_moments2]

/-- The literal row 27 is the subspace with zero total and first moments. -/
theorem row27_mem_iff_inJ2 (B : Submodule K V)
    (hB : ∀ w, maskHas (regularRows 27).mask w ↔ decode w ∈ B) (v : V) :
    v ∈ B ↔ inJ2 v :=
  mem_iff_of_mask_characterization B (by rwa [row27_mask] at hB) j2Mask_characterization v

/-- The augmentation of the literal head-three row 27 has zero moments
through degree two. -/
theorem row27_augmentation (B : Submodule K V)
    (hB : ∀ w, maskHas (regularRows 27).mask w ↔ decode w ∈ B)
    (hhead : Nat.card B = 8 * Nat.card (augmentation B)) (v : V) :
    v ∈ augmentation B ↔ inJ3 v := by
  have hj := row27_mem_iff_inJ2 B hB
  have hle : augmentation B ≤ moments3 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,u⟩,rfl⟩
    change delta a u.val ∈ moments3
    apply (mem_moments3 _).mpr
    obtain ⟨hp,hf⟩ := (hj _).mp u.property
    exact ⟨⟨parity_delta _ _, fun i => by rw [first_delta, hp, mul_zero]⟩, fun i j => by
      rw [second_delta, hf i, hf j, hp]
      simp⟩
  have hcB := card_mask_matches hB
  rw [row27_mask,j2Mask_card] at hcB
  have hcD := card_mask_matches (fun w => (j3Mask_characterization w).trans (mem_moments3 _).symm)
  rw [j3Mask_card] at hcD
  have he := augmentation_eq_of_le_card B moments3 hle (by omega)
  rw [he, mem_moments3]

/-- A head-three regular module absorbs the square of a lift whenever the three
lifts have independent XOR directions and their mixed residues lie in its augmentation. -/
theorem square_mem_augmentation_of_head_three_row (B : Submodule K V)
    (hrow : ∃ i : Fin 47, (i = 27 ∨ i = 45) ∧
      ∀ w, maskHas (regularRows i).mask w ↔ decode w ∈ B)
    (hhead : Nat.card B = 8 * Nat.card (augmentation B))
    (a b c : BitVec 3) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (habc : a ^^^ b ≠ c)
    (u v w : V) (hu : delta a u ∈ B) (hv : delta b v ∈ B) (hw : delta c w ∈ B)
    (h₁ : delta b u + delta a v ∈ augmentation B)
    (h₂ : delta c u + delta a w ∈ augmentation B) :
    delta a u ∈ augmentation B := by
  obtain ⟨i, hi, hB⟩ := hrow
  rcases hi with rfl | rfl
  · have hAug := row27_augmentation B hB hhead
    have hJ2 := row27_mem_iff_inJ2 B hB
    exact (hAug _).mpr (square_inJ3_of_mixed_inJ3 a b c ha hb hc hab hac hbc habc
      u v w ((hJ2 _).mp hu) ((hJ2 _).mp hv) ((hJ2 _).mp hw) ((hAug _).mp h₁) ((hAug _).mp h₂))
  · have hAug := row45_augmentation B hB hhead
    exact (hAug _).mpr (square_inJ2_of_mixed_inJ2 a b ha hb hab u v ((hAug _).mp h₁))

/-- info: 'Erdos1162.ElementaryEightModule.square_mem_augmentation_of_head_three_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms square_mem_augmentation_of_head_three_row

end Erdos1162.ElementaryEightModule
