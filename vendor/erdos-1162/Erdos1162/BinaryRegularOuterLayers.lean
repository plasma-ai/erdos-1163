module

public import Erdos1162.BinaryRegularOuterLayerData
public import Erdos1162.BinaryPairProducts
public import Erdos1162.BinaryParityGraphRecovery
public import Erdos1162.ElementaryEightAugmentationChart
import Mathlib.FieldTheory.Finiteness

/-!
# Regular K46 layer pairs within the four-generator budget

`regular_layers_of_rank_budget` treats a stable subspace `W` for a group with cyclic block
coordinates on eight blocks of size two, whose block group acts as the regular translations of `𝔽₂³`
and whose block-kernel normal space is the K46 row. If the augmentations of the pair-sum layer and
of the pair-constant layer together with the pair products leave room for four more generators, then
either these layers are the constants and the parity kernel, or the block-kernel normal space and
everything. The proof reads the layers as rows of `BinaryRegularOuterLayerData`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace Erdos1162.BinaryRegularOuterLayers

open Equiv ElementaryEightModule
open BinaryPermutationGeneration (Stable)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance (n : ℕ) : Finite (BitVec n) :=
  Finite.of_injective BitVec.toFin (fun _ _ h => BitVec.eq_of_toNat_eq (congrArg Fin.val h))

private theorem finrank_lower_of_words (Q : Submodule K V) (ws : List Word)
    (hn : (xorSums ws).Nodup) (hW : ∀ w ∈ ws, decode w ∈ Q) :
    ws.length ≤ Module.finrank K Q := by
  have hl (xs : List Word) : (xorSums xs).length = 2 ^ xs.length := by
    induction xs with
    | nil => rfl
    | cons w xs ih => simp [xorSums, ih, pow_succ, Nat.mul_two]
  let codes := (xorSums ws).toFinset
  let f : ↥codes → Q := fun w => ⟨decode w.val, xorSums_sound Q hW w.val (List.mem_toFinset.mp w.property)⟩
  have hi : Function.Injective f := fun x y hh =>
    Subtype.ext (decode_injective (congrArg Subtype.val hh))
  have h := Nat.card_le_card_of_injective f hi
  rw [Nat.card_eq_fintype_card (α := ↥codes), Fintype.card_coe] at h
  change (xorSums ws).toFinset.card ≤ _ at h
  have hk : Nat.card K = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [List.toFinset_card_of_nodup hn, hl, Module.natCard_eq_pow_finrank (K := K), hk] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h

private theorem finrank_row (Q : Submodule K V) (i : Fin 47)
    (hi : ∀ w, maskHas (regularRows i).mask w ↔ decode w ∈ Q) :
    Module.finrank K Q = (basisWords i).length := by
  have h := (card_mask_matches hi).symm.trans (card_row i)
  have hk : Nat.card K = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [Module.natCard_eq_pow_finrank (K := K), hk] at h
  exact (Nat.pow_right_injective (by decide : 1 < (2:ℕ))) h

private theorem augmentation_word_mem (M : Submodule K V) (i : Fin 47)
    (hi : ∀ w, maskHas (regularRows i).mask w ↔ decode w ∈ M)
    {w : Word} (hw : w ∈ augmentationWords i) : decode w ∈ augmentation M := by
  obtain ⟨g, _, h⟩ := List.mem_flatMap.mp hw
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
  have hvM := (hi _).mp (List.all_eq_true.mp (basis_in_row i) _ hv)
  rw [show shift g v ^^^ v = displacement g v from rfl, decode_displacement]
  exact Submodule.subset_span ⟨(g, ⟨decode v, hvM⟩), rfl⟩

private theorem decode_and (k s : Word) : decode (k &&& s) = decode k * decode s := by
  funext i
  simp only [decode, BitVec.getLsbD_and, Pi.mul_apply]
  cases k.getLsbD i.toNat <;> cases s.getLsbD i.toNat <;> decide

private theorem decode_congr (e : Fin 8 ≃ BitVec 3) (v : Fin 8 → K) :
    (fun i => decode (encode (elementaryEightLabelMap e v)) (e i)) = v := by
  rw [decode_encode]
  funext i
  change v (e.symm (e i)) = v i
  rw [e.symm_apply_apply]

private theorem decode_mem_map_iff (e : Fin 8 ≃ BitVec 3)
    (S : Submodule K (Fin 8 → K)) (w : Word) :
    decode w ∈ S.map (elementaryEightLabelMap e).toLinearMap ↔ (fun i => decode w (e i)) ∈ S := by
  let L := elementaryEightLabelMap e
  have hEq : L (fun i => decode w (e i)) = decode w := by
    funext i
    change decode w (e (e.symm i)) = decode w i
    rw [e.apply_symm_apply]
  constructor
  · intro hw
    obtain ⟨u, hu, hu'⟩ := Submodule.mem_map.mp hw
    exact L.injective (hu'.trans hEq.symm) ▸ hu
  · intro hw
    exact Submodule.mem_map.mpr ⟨_, hw, hEq⟩

private theorem constant_of_row (e : Fin 8 ≃ BitVec 3) (S : Submodule K (Fin 8 → K))
    (hS : ∀ w, maskHas (regularRows 1).mask w ↔ decode w ∈ S.map (elementaryEightLabelMap e).toLinearMap) :
    S = Submodule.span K ({1} : Set (Fin 8 → K)) := by
  have hfull : (fun i => decode (255 : Word) (e i)) = (1 : Fin 8 → K) := by
    funext i
    exact (show ∀ j : BitVec 3, decode 255 j = 1 by decide +kernel) (e i)
  refine le_antisymm ?_ ?_
  · intro v hv
    let w := encode (elementaryEightLabelMap e v)
    have heq : (fun i => decode w (e i)) = v := decode_congr e v
    rw [← heq] at hv ⊢
    have hm := (decode_mem_map_iff e S w).mpr hv
    rcases (constant_row w).mp ((hS w).mpr hm) with hz | ho
    · rw [hz, decode_zero]
      exact Submodule.zero_mem _
    · rw [ho, hfull]
      exact Submodule.subset_span (Set.mem_singleton _)
  · apply Submodule.span_le.mpr
    rintro _ rfl
    rw [← hfull]
    exact (decode_mem_map_iff e S 255).mp ((hS 255).mp ((constant_row 255).mpr (Or.inr rfl)))

private theorem parity_of_row (e : Fin 8 ≃ BitVec 3) (L : Submodule K (Fin 8 → K))
    (hL : ∀ w, maskHas (regularRows 45).mask w ↔ decode w ∈ L.map (elementaryEightLabelMap e).toLinearMap) :
    L = BinaryParityGraph.parity.ker := by
  ext v
  let w := encode (elementaryEightLabelMap e v)
  have heq : (fun i => decode w (e i)) = v := decode_congr e v
  rw [← heq, ← decode_mem_map_iff e L w, ← hL w, parity_row, LinearMap.mem_ker]
  change ((∑ i : Fin 8, decode w (naturalXorLabel i)) = 0) ↔ ((∑ i : Fin 8, decode w (e i)) = 0)
  rw [← Equiv.sum_comp (e.trans naturalXorLabel.symm) (fun i => decode w (naturalXorLabel i))]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]

/-- The two regular K46 layer pairs compatible with the four-generator
budget, with the original sum and constant layers retained. -/
theorem regular_layers_of_rank_budget
    {I : Type} {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))
    (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3) (hc : Function.Surjective c)
    (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (W : Submodule K (I → K)) (hW : Stable T W)
    (hK : ∀ w, maskHas (regularRows 27).mask w ↔
      decode w ∈ (E.normalSpace E.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap)
    (hwide : Module.finrank K (binaryAugmentation E.blockPerm.range (E.pairSumLayer W)) +
        Module.finrank K ↥(binaryAugmentation E.blockPerm.range (E.pairConstantLayer W) ⊔
          Submodule.span K (E.pairProducts W)) + 4 ≤
        Module.finrank K (E.pairSumLayer W) + Module.finrank K (E.pairConstantLayer W)) :
    (E.pairSumLayer W = Submodule.span K ({1} : Set (Fin 8 → K)) ∧
      E.pairConstantLayer W = BinaryParityGraph.parity.ker) ∨
    (E.pairSumLayer W = E.normalSpace E.blockKernel le_rfl ∧ E.pairConstantLayer W = ⊤) := by
  let S := E.pairSumLayer W
  let L := E.pairConstantLayer W
  let P := Submodule.span K (E.pairProducts W)
  let A := elementaryEightLabelMap e
  obtain ⟨i, hS⟩ := regular_submodule_row _
    (elementaryEightLabelMap_stable e c hc he (E.pairSumLayer_stable hW))
  obtain ⟨j, hL⟩ := regular_submodule_row _
    (elementaryEightLabelMap_stable e c hc he (E.pairConstantLayer_stable hW))
  have hprod (w : Word) (hw : w ∈ productWords i) : decode w ∈ P.map A.toLinearMap := by
    obtain ⟨k, hk, h⟩ := List.mem_flatMap.mp hw
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
    obtain ⟨uv, huv, hu⟩ := Submodule.mem_map.mp ((hK _).mp (List.all_eq_true.mp (basis_in_row 27) _ hk))
    obtain ⟨sv, hsv, hs'⟩ := Submodule.mem_map.mp ((hS _).mp (List.all_eq_true.mp (basis_in_row i) _ hs))
    refine Submodule.mem_map.mpr ⟨uv * sv, Submodule.subset_span ⟨uv, huv, sv, hsv, rfl⟩, ?_⟩
    rw [decode_and, ← hu, ← hs']
    rfl
  have hcompat : Compatible i j := by
    apply List.all_eq_true.mpr
    intro w hw
    exact (hL w).mpr (Submodule.map_mono (E.pairProducts_span_le_constant_layer W hW) (hprod w hw))
  obtain ⟨p, hp, hp'⟩ := compatible_covered i j hcompat
  subst i
  subst j
  have dim_map (Q : Submodule K (Fin 8 → K)) :
      Module.finrank K (Q.map A.toLinearMap) = Module.finrank K Q :=
    (Submodule.equivMapOfInjective A.toLinearMap A.injective Q).finrank_eq.symm
  have hdimS := finrank_row _ _ hS
  have hdimL := finrank_row _ _ hL
  rw [dim_map] at hdimS hdimL
  have hA : (augBasis (plans p).source).length ≤ Module.finrank K (binaryAugmentation E.blockPerm.range S) := by
    rw [← dim_map, elementaryEightLabelMap_augmentation e c hc he]
    have h := augmentation_checked (plans p).source
    refine finrank_lower_of_words _ _ h.2 (fun w hw => ?_)
    exact augmentation_word_mem _ _ hS (of_decide_eq_true (List.all_eq_true.mp h.1 _ hw))
  have hD : (plans p).denominator.length ≤ Module.finrank K ↥(binaryAugmentation E.blockPerm.range L ⊔ P) := by
    rw [← dim_map, Submodule.map_sup, elementaryEightLabelMap_augmentation e c hc he]
    have h := denominators_checked p
    refine finrank_lower_of_words _ _ h.2 (fun w hw => ?_)
    rcases List.mem_append.mp (of_decide_eq_true (List.all_eq_true.mp h.1 _ hw)) with haug | hmul
    · exact Submodule.mem_sup_left (augmentation_word_mem _ _ hL haug)
    · exact Submodule.mem_sup_right (hprod w hmul)
  have hcrit := critical_checked p (by
    rw [← hdimS, ← hdimL]
    exact (Nat.add_le_add_right (Nat.add_le_add hA hD) 4).trans hwide)
  rcases hcrit with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha] at hS
    rw [hb] at hL
    exact Or.inl ⟨constant_of_row e S hS, parity_of_row e L hL⟩
  · rw [ha] at hS
    rw [hb] at hL
    right
    constructor
    · apply Submodule.map_injective_of_injective (f := A.toLinearMap) A.injective
      ext v
      rw [← decode_encode v, ← hS, hK]
    · apply top_unique
      intro v _
      rw [← decode_congr e v]
      exact (decode_mem_map_iff e L _).mp ((hL _).mp (full_row _))

end Erdos1162.BinaryRegularOuterLayers
