module

public import Erdos1162.BinaryPairAugmentationLayers
public import Erdos1162.BinaryRegularOuterLayerData
public import Erdos1162.ElementaryEightAugmentationChart
public import Erdos1162.ElementaryEightSaturation
import Lean.Elab.Tactic.Omega
import Mathlib.FieldTheory.Finiteness

/-!
# Large head-three layers in the regular sectors

Let a 2-group have an outer kernel needing three ambient normal generators and an inner frame
realizing all translations on eight blocks. Write `W` for the outer kernel flip space. For inner
kernel row `45` and `dim W > 11`, the constant layer is full and the sum-layer row and dimension of
`W` are respectively `(45, 15)` or `(27, 12)` (`regular45_large_head_three_layers`), while for inner
kernel row `27` and `dim W > 12`, the constant layer is full and the pair is `(45, 15)`
(`regular46_large_head_three_layers`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Erdos1162.CyclicBlockCoordinates

open Equiv ElementaryEightModule
open BinaryPermutationGeneration (Stable shift)
open BinaryRegularOuterLayers (basisWords basis_in_row card_row full_row)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance (n : ℕ) : Finite (BitVec n) :=
  Finite.of_injective BitVec.toFin (fun _ _ h => BitVec.eq_of_toNat_eq (congrArg Fin.val h))

/-- The actual eight-label layer represented by a checked row in the XOR chart. -/
abbrev RegularLayerRow (e : Fin 8 ≃ BitVec 3) (M : Submodule K (Fin 8 → K)) (i : Fin 47) : Prop :=
  ∀ w, maskHas (regularRows i).mask w ↔ decode w ∈ M.map (elementaryEightLabelMap e).toLinearMap

private theorem layer_row_finrank (e : Fin 8 ≃ BitVec 3) {M : Submodule K (Fin 8 → K)} {i : Fin 47}
    (h : RegularLayerRow e M i) : Module.finrank K M = (basisWords i).length := by
  have hc := (card_mask_matches h).symm.trans (card_row i)
  have hk : Nat.card K = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [Module.natCard_eq_pow_finrank (K := K), hk] at hc
  rw [← (Submodule.equivMapOfInjective (elementaryEightLabelMap e).toLinearMap
    (elementaryEightLabelMap e).injective M).finrank_eq] at hc
  exact (Nat.pow_right_injective (by decide +kernel : 1 < (2 : ℕ))) hc

private theorem proper_row_subset_parity : ∀ i : Fin 47, i ≠ 46 →
    (regularRows i).mask &&& (regularRows 45).mask = (regularRows i).mask := by
  decide +kernel

private theorem proper_row_mem_parity {i : Fin 47} (hi : i ≠ 46) {w : Word}
    (hw : maskHas (regularRows i).mask w) : maskHas (regularRows 45).mask w := by
  have he := congrArg (fun m : Mask => m.getLsbD w.toNat) (proper_row_subset_parity i hi)
  change (regularRows i).mask.getLsbD w.toNat = true at hw
  change (regularRows 45).mask.getLsbD w.toNat = true
  simpa only [BitVec.getLsbD_and, hw, Bool.true_and] using he

private def hasOddProduct (k s : Fin 47) : Bool :=
  (basisWords k).any fun a => (basisWords s).any fun b => !maskHas (regularRows 45).mask (a &&& b)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem odd_products_checked : ∀ i : Fin 47,
    (8 < (basisWords 45).length + (basisWords i).length → hasOddProduct 45 i = true) ∧
    (8 < (basisWords 27).length + (basisWords i).length → hasOddProduct 27 i = true) := by
  decide +kernel

private theorem decode_and (a b : Word) : decode (a &&& b) = decode a * decode b := by
  funext i
  simp only [decode, BitVec.getLsbD_and, Pi.mul_apply]
  cases a.getLsbD i.toNat <;> cases b.getLsbD i.toNat <;> decide +kernel

variable {I : Type} [Finite I] {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))

omit [Finite I] in
private theorem pairProducts_stable (W : Submodule K (I → K)) (hW : Stable T W) :
    Stable E.blockPerm.range (Submodule.span K (E.pairProducts W)) := by
  intro g v hv
  let P := Submodule.span K (E.pairProducts W)
  have h : P ≤ P.comap (shift g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, b, hb, rfl⟩
    change shift g (fun i => a i * b i) ∈ P
    exact Submodule.subset_span
      ⟨shift g a, E.normalSpace_stable E.blockKernel le_rfl g a ha,
        shift g b, E.pairSumLayer_stable hW g b hb, rfl⟩
  exact h hv

omit [Finite I] in
private theorem products_eq_top_of_large_dimensions (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3)
    (hc : Function.Surjective c) (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (W : Submodule K (I → K)) (hW : Stable T W) {j : Fin 47} (hj : j = 45 ∨ j = 27)
    (hJ : RegularLayerRow e (E.normalSpace E.blockKernel le_rfl) j)
    (hlarge : 8 < Module.finrank K (E.normalSpace E.blockKernel le_rfl) +
      Module.finrank K (E.pairSumLayer W)) :
    Submodule.span K (E.pairProducts W) = ⊤ := by
  let P := Submodule.span K (E.pairProducts W)
  let A := elementaryEightLabelMap e
  obtain ⟨i,hS⟩ := regular_submodule_row _ (elementaryEightLabelMap_stable e c hc he (E.pairSumLayer_stable hW))
  obtain ⟨l,hP⟩ := regular_submodule_row _
    (elementaryEightLabelMap_stable e c hc he (E.pairProducts_stable W hW))
  have hdS := layer_row_finrank e hS
  rw [layer_row_finrank e hJ, hdS] at hlarge
  have hOdd : hasOddProduct j i = true := by
    rcases hj with rfl | rfl
    · exact (odd_products_checked i).1 hlarge
    · exact (odd_products_checked i).2 hlarge
  obtain ⟨a,ha,hh⟩ := List.any_eq_true.mp hOdd
  obtain ⟨b,hb,hOdd⟩ := List.any_eq_true.mp hh
  obtain ⟨x,hx,hxe⟩ := Submodule.mem_map.mp ((hJ a).mp (List.all_eq_true.mp (basis_in_row j) a ha))
  obtain ⟨y,hy,hye⟩ := Submodule.mem_map.mp ((hS b).mp (List.all_eq_true.mp (basis_in_row i) b hb))
  have hp : decode (a &&& b) ∈ P.map A.toLinearMap := by
    refine Submodule.mem_map.mpr ⟨x * y, Submodule.subset_span ⟨x,hx,y,hy,rfl⟩, ?_⟩
    rw [decode_and, ← hxe, ← hye]
    rfl
  have hl : l = 46 := by
    by_contra hn
    have hfalse := proper_row_mem_parity hn ((hP _).mpr hp)
    simp [hfalse] at hOdd
  subst l
  apply top_unique
  intro v _
  obtain ⟨u,hu,hue⟩ := Submodule.mem_map.mp ((hP _).mp (full_row (encode (A v))))
  rw [decode_encode] at hue
  exact A.injective hue ▸ hu

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

private theorem large_head_three_layers_of_dimension_sum
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))
    (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3) (hc : Function.Surjective c)
    (he : ∀ g i, e (g • i) = c g ^^^ e i)
    {j : Fin 47} (hj : j = 45 ∨ j = 27)
    (hJ : RegularLayerRow e (E.normalSpace E.blockKernel le_rfl) j)
    (hU : IsPGroup 2 U) (hhead : normalGenerationNumber F.blockKernel = 3)
    (hlarge : 8 < Module.finrank K (E.normalSpace E.blockKernel le_rfl) +
      Module.finrank K (E.pairSumLayer (F.normalSpace F.blockKernel le_rfl))) :
    let W := F.normalSpace F.blockKernel le_rfl
    E.pairConstantLayer W = ⊤ ∧
      ((RegularLayerRow e (E.pairSumLayer W) 45 ∧ Module.finrank K W = 15) ∨
        (RegularLayerRow e (E.pairSumLayer W) 27 ∧ Module.finrank K W = 12)) := by
  let W := F.normalSpace F.blockKernel le_rfl
  let S := E.pairSumLayer W
  let L := E.pairConstantLayer W
  let D := E.pairConstantLayer (binaryAugmentation F.blockPerm.range W)
  let A := elementaryEightLabelMap e
  have hW := F.normalSpace_stable F.blockKernel le_rfl
  have hP := E.products_eq_top_of_large_dimensions e c hc he W hW hj hJ hlarge
  have hL : L = ⊤ := top_le_iff.mp (hP ▸ E.pairProducts_span_le_constant_layer W hW)
  have hD : D = ⊤ := top_le_iff.mp (hP ▸ E.pairProducts_span_le_constant_augmentation W)
  have hd := F.normalGen_add_pair_augmentation_finrank E hU F.blockKernel le_rfl
  change normalGenerationNumber F.blockKernel + Module.finrank K (binaryAugmentation E.blockPerm.range S) + Module.finrank K D =
    Module.finrank K S + Module.finrank K L at hd
  rw [hhead, hL, hD] at hd
  have hdim : Module.finrank K S = 3 + Module.finrank K (binaryAugmentation E.blockPerm.range S) := by omega
  have hAug := elementaryEightLabelMap_augmentation e c hc he S
  have hcard (M : Submodule K (Fin 8 → K)) :
      Nat.card (M.map A.toLinearMap) = 2 ^ Module.finrank K M := by
    rw [← Nat.card_congr (Submodule.equivMapOfInjective A.toLinearMap A.injective M).toEquiv,
      Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card (α := K), ZMod.card]
  have hHead : Nat.card (S.map A.toLinearMap) = 8 * Nat.card (augmentation (S.map A.toLinearMap)) := by
    rw [← hAug, hcard, hcard, hdim, pow_add]
    rfl
  obtain ⟨i,hi,hSi⟩ := head_three_rows (S.map A.toLinearMap)
    (elementaryEightLabelMap_stable e c hc he (E.pairSumLayer_stable hW)) hHead
  have hdimS := layer_row_finrank e hSi
  have hdimW := E.finrank_eq_pairSumLayer_add_pairConstantLayer W
  change Module.finrank K W = Module.finrank K S + Module.finrank K L at hdimW
  rw [hL, finrank_top] at hdimW
  have hEight : Module.finrank K (Fin 8 → K) = 8 := by simp
  rw [hEight, hdimS] at hdimW
  refine ⟨hL,?_⟩
  rcases hi with rfl | rfl
  · exact Or.inr ⟨hSi, hdimW.trans (by decide +kernel)⟩
  · exact Or.inl ⟨hSi, hdimW.trans (by decide +kernel)⟩

/-- Above dimension eleven, the regular row45 sector has a full constant layer and either head-three sum row. -/
theorem regular45_large_head_three_layers
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))
    (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3) (hc : Function.Surjective c)
    (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (hJ : RegularLayerRow e (E.normalSpace E.blockKernel le_rfl) 45)
    (hU : IsPGroup 2 U) (hhead : normalGenerationNumber F.blockKernel = 3)
    (hdim : 11 < Module.finrank K (F.normalSpace F.blockKernel le_rfl)) :
    let W := F.normalSpace F.blockKernel le_rfl
    E.pairConstantLayer W = ⊤ ∧
      ((RegularLayerRow e (E.pairSumLayer W) 45 ∧ Module.finrank K W = 15) ∨
        (RegularLayerRow e (E.pairSumLayer W) 27 ∧ Module.finrank K W = 12)) := by
  let W := F.normalSpace F.blockKernel le_rfl
  have hdJ : Module.finrank K (E.normalSpace E.blockKernel le_rfl) = 7 :=
    (layer_row_finrank e hJ).trans (by decide +kernel)
  have hL := (Submodule.finrank_le (E.pairConstantLayer W)).trans
    (show Module.finrank K (Fin 8 → K) ≤ 8 by simp)
  change Module.finrank K (E.pairConstantLayer W) ≤ 8 at hL
  have hW := E.finrank_eq_pairSumLayer_add_pairConstantLayer W
  change Module.finrank K W = Module.finrank K (E.pairSumLayer W) +
    Module.finrank K (E.pairConstantLayer W) at hW
  change 11 < Module.finrank K W at hdim
  have hLarge : 8 < Module.finrank K (E.normalSpace E.blockKernel le_rfl) +
      Module.finrank K (E.pairSumLayer W) := by omega
  exact F.large_head_three_layers_of_dimension_sum E e c hc he (Or.inl rfl) hJ hU hhead hLarge

/-- Above dimension twelve, native row27 forces the full constant layer and sum row45. -/
theorem regular46_large_head_three_layers
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))
    (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3) (hc : Function.Surjective c)
    (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (hJ : RegularLayerRow e (E.normalSpace E.blockKernel le_rfl) 27)
    (hU : IsPGroup 2 U) (hhead : normalGenerationNumber F.blockKernel = 3)
    (hdim : 12 < Module.finrank K (F.normalSpace F.blockKernel le_rfl)) :
    let W := F.normalSpace F.blockKernel le_rfl
    E.pairConstantLayer W = ⊤ ∧ RegularLayerRow e (E.pairSumLayer W) 45 ∧
      Module.finrank K W = 15 := by
  let W := F.normalSpace F.blockKernel le_rfl
  have hdJ : Module.finrank K (E.normalSpace E.blockKernel le_rfl) = 4 :=
    (layer_row_finrank e hJ).trans (by decide +kernel)
  have hL := (Submodule.finrank_le (E.pairConstantLayer W)).trans
    (show Module.finrank K (Fin 8 → K) ≤ 8 by simp)
  change Module.finrank K (E.pairConstantLayer W) ≤ 8 at hL
  have hW := E.finrank_eq_pairSumLayer_add_pairConstantLayer W
  change Module.finrank K W = Module.finrank K (E.pairSumLayer W) +
    Module.finrank K (E.pairConstantLayer W) at hW
  change 12 < Module.finrank K W at hdim
  have hLarge : 8 < Module.finrank K (E.normalSpace E.blockKernel le_rfl) +
      Module.finrank K (E.pairSumLayer W) := by omega
  obtain ⟨hFull,h45 | h27⟩ :=
    F.large_head_three_layers_of_dimension_sum E e c hc he (Or.inr rfl) hJ hU hhead hLarge
  · exact ⟨hFull,h45⟩
  · exact (Nat.ne_of_gt hdim h27.2).elim

/-- info: 'Erdos1162.CyclicBlockCoordinates.regular45_large_head_three_layers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms regular45_large_head_three_layers

/-- info: 'Erdos1162.CyclicBlockCoordinates.regular46_large_head_three_layers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms regular46_large_head_three_layers

end Erdos1162.CyclicBlockCoordinates
