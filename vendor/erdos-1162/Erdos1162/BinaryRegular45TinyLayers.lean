module

public import Erdos1162.BinaryRegular45TinyStabilizer
public import Erdos1162.BinaryPairAugmentationLayers
public import Erdos1162.ElementaryEightModuleSeeds
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Even and pair-sum layers in the regular45 tiny case

On eight pair blocks, pair summation preserves total parity and pulls each subspace `A` back to one
of order `256 * |A|`. If the block top is transitive and the kernel flip space is the full even
space, every invariant subspace on the sixteen points of order at most eight has zero pair sums
(`regular45_tiny_le_pairSum_ker`). For the full translation action on the eight blocks, each
invariant block subspace of order at most eight is even and admits an outside even vector whose
translate differences lie in it (`regular45_tiny_even_interval`).
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace Erdos1162.CyclicBlockCoordinates

open Equiv MulAction BinaryPermutationGeneration

local instance : Fintype (BitVec 3) :=
  Fintype.ofEquiv (Fin (2 ^ 3)) BitVec.equivFin.toEquiv.symm

/-- The subspace of binary words with even coordinate sum. -/
def evenSpace (I : Type*) [Fintype I] : Submodule (ZMod 2) (I → ZMod 2) :=
  (∑ i : I, (LinearMap.proj i : (I → ZMod 2) →ₗ[ZMod 2] ZMod 2)).ker

@[simp] theorem mem_evenSpace {I : Type*} [Fintype I] (v : I → ZMod 2) :
    v ∈ evenSpace I ↔ ∑ i, v i = 0 := by
  simp [evenSpace,LinearMap.sum_apply]

private theorem card_even_eight : Nat.card (evenSpace (Fin 8)) = 128 := by
  let f : (Fin 8 → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ∑ i, LinearMap.proj i
  have hs : Function.Surjective f := by
    intro a
    refine ⟨Pi.single 0 a,?_⟩
    simp [f,LinearMap.sum_apply]
  have hdim := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self,
    Module.finrank_pi,Fintype.card_fin] at hdim
  change Nat.card f.ker = 128
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod,
    show Module.finrank (ZMod 2) f.ker = 7 by omega]
  decide +kernel

variable {I : Type} {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))

theorem pairSum_surjective : Function.Surjective E.pairSum := by
  intro v
  let w : I → ZMod 2 := fun i => if (E.coordinateEquiv.symm i).2 = 0 then v (E.coordinateEquiv.symm i).1 else 0
  refine ⟨w,?_⟩
  funext i
  change w (E.coordinateEquiv (i,0)) + w (E.coordinateEquiv (i,1)) = v i
  simp [w]

theorem pairSum_pairConstant_eq_zero (v : Fin 8 → ZMod 2) :
    E.pairSum (E.pairConstant v) = 0 := by
  rw [← LinearMap.mem_ker,E.pairSum_ker_eq_range_pairConstant]
  exact ⟨v,rfl⟩

/-- The sum over all pair sums is the sum over the original points. -/
theorem sum_pairSum [Fintype I] (v : I → ZMod 2) : ∑ j, E.pairSum v j = ∑ i, v i := by
  calc
    _ = ∑ i : Fin 8 × ZMod 2, v (E.coordinateEquiv i) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      change E.pairSum v j = ∑ a : Fin 2, v (E.coordinateEquiv (j,a))
      rw [Fin.sum_univ_two]
      rfl
    _ = _ := Fintype.sum_equiv E.coordinateEquiv _ _ (fun _ => rfl)

theorem pairSum_shift_regular (t : T) (v : I → ZMod 2) :
    E.pairSum (shift t v) = shift (E.blockPerm.rangeRestrict t) (E.pairSum v) := by
  funext i
  change v ((t⁻¹ : T).val (E.coordinateEquiv (i,0))) + v ((t⁻¹ : T).val (E.coordinateEquiv (i,1))) =
    v (E.coordinateEquiv ((E.blockPerm t)⁻¹ i,0)) + v (E.coordinateEquiv ((E.blockPerm t)⁻¹ i,1))
  rw [E.apply_coordinateEquiv,E.apply_coordinateEquiv,map_inv]
  rcases (show ∀ a : ZMod 2,a = 0 ∨ a = 1 by decide +kernel) (E.displacement t⁻¹ i) with h | h
  · rw [h,zero_add,add_zero]
  · rw [h,zero_add,show (1 : ZMod 2)+1 = 0 by decide +kernel,add_comm]

theorem card_pairSum_preimage [Finite I] (A : Submodule (ZMod 2) (Fin 8 → ZMod 2)) :
    Nat.card (A.comap E.pairSum) = Nat.card A * 256 := by
  let M := A.comap E.pairSum
  have hS : E.pairSumLayer M = A := Submodule.map_comap_eq_of_surjective E.pairSum_surjective A
  have hL : E.pairConstantLayer M = ⊤ := by
    apply top_unique
    intro v _
    change E.pairSum (E.pairConstant v) ∈ A
    rw [E.pairSum_pairConstant_eq_zero]
    exact A.zero_mem
  have h := E.finrank_eq_pairSumLayer_add_pairConstantLayer M
  rw [hS,hL,finrank_top,Module.finrank_pi,Fintype.card_fin] at h
  let : Fintype I := Fintype.ofFinite I
  change Nat.card M = _
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := M),
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := A),Nat.card_zmod,h,pow_add]
  rfl

private theorem card_pairConstantLayer_le [Finite I] (M : Submodule (ZMod 2) (I → ZMod 2)) :
    Nat.card (E.pairConstantLayer M) ≤ Nat.card M := by
  let : Fintype I := Fintype.ofFinite I
  let f (v : E.pairConstantLayer M) : M := ⟨E.pairConstant v.val,v.property⟩
  exact Nat.card_le_card_of_injective f (fun _ _ h =>
    Subtype.ext (E.pairConstant_injective (congrArg Subtype.val h)))

/-- A tiny stable subspace over the full even inner kernel is carried by the
lower constant layer. -/
theorem regular45_tiny_le_pairSum_ker [Finite I] [IsPretransitive E.blockPerm.range (Fin 8)]
    (hInner : E.normalSpace E.blockKernel le_rfl = evenSpace (Fin 8))
    (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable T M) (hcard : Nat.card M ≤ 8) :
    M ≤ E.pairSum.ker := by
  let A := E.pairConstantLayer M
  have hA : Nat.card A ≤ 8 := (E.card_pairConstantLayer_le M).trans hcard
  have hprod {k s : Fin 8 → ZMod 2} (hk : k ∈ evenSpace (Fin 8))
      (hs : s ∈ E.pairSumLayer M) : (fun i => k i * s i) ∈ A :=
    E.pair_product_mem_constant_layer M hM (hInner.symm ▸ hk) hs
  intro v hv
  rw [LinearMap.mem_ker]
  by_contra hnon
  let s := E.pairSum v
  have hs : s ∈ E.pairSumLayer M := Submodule.mem_map_of_mem hv
  by_cases hone : s = 1
  · have hle : evenSpace (Fin 8) ≤ A := by
      intro k hk
      simpa only [hone,Pi.one_apply,mul_one] using hprod hk hs
    have hc := Nat.card_le_card_of_injective _ (Submodule.inclusion_injective hle)
    rw [card_even_eight] at hc
    omega
  · have hex (w : Fin 8 → ZMod 2) (a : ZMod 2) (h : w ≠ fun _ => a) :
        ∃ i, w i ≠ a := by
      by_contra! h'
      exact h (funext h')
    obtain ⟨i,hi⟩ := hex s 0 hnon
    obtain ⟨j,hj⟩ := hex s 1 hone
    have hbinary : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide +kernel
    have hi' := (hbinary (s i)).resolve_left hi
    have hj' := (hbinary (s j)).resolve_right hj
    have hij : i ≠ j := fun he => zero_ne_one (hj'.symm.trans (he ▸ hi'))
    have hpair : Pi.single i 1 + Pi.single j 1 ∈ evenSpace (Fin 8) := by
      rw [mem_evenSpace]
      simp [Finset.sum_add_distrib,CharTwo.add_self_eq_zero]
    have hsingle : Pi.single i 1 ∈ A := by
      convert hprod hpair hs using 1
      funext q
      by_cases hqi : q = i
      · subst q
        simp [hij,hi']
      · by_cases hqj : q = j
        · subst q
          simp [hij.symm,hj']
        · simp [hqi,hqj]
    have hall (q : Fin 8) : Pi.single q 1 ∈ A := by
      obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq E.blockPerm.range i q
      have hg := E.pairConstantLayer_stable hM g (Pi.single i (1 : ZMod 2)) hsingle
      convert hg using 1
      funext j
      simp only [shift_apply,Pi.single_apply]
      simp only [show j = g • i ↔ g⁻¹ • j = i from ⟨fun h => by rw [h,inv_smul_smul],
        fun h => by rw [← h,smul_inv_smul]⟩]
    have hfull : A = ⊤ := by
      apply top_unique
      intro w _
      rw [← LinearMap.sum_single_apply (φ := fun _ : Fin 8 => ZMod 2) w]
      apply A.sum_mem
      intro q _
      rw [← mul_one (w q), ← smul_eq_mul, Pi.single_smul]
      exact A.smul_mem _ (hall q)
    rw [hfull,Nat.card_congr (Submodule.topEquiv (R := ZMod 2)
      (M := Fin 8 → ZMod 2)).toEquiv,Nat.card_fun,Nat.card_zmod,Nat.card_fin] at hA
    norm_num at hA

private def intervalWord (i : Fin 47) : BitVec 8 :=
  (![255,15,15,15,15,15,15,15,51,15,15,15,15,6,5,3] : Fin 16 → BitVec 8) (Fin.ofNat 16 i.val)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem intervalWord_check : ∀ i : Fin 47,
    (ElementaryEightModule.maskFinset (ElementaryEightModule.regularRows i).mask).card ≤ 8 →
    (∀ w : Fin 256, ElementaryEightModule.maskHas (ElementaryEightModule.regularRows i).mask
      (BitVec.ofFin w) → ∑ j : Fin 8, ElementaryEightModule.decode (BitVec.ofFin w) (BitVec.ofFin j) = 0) ∧
    (∑ j : Fin 8, ElementaryEightModule.decode (intervalWord i) (BitVec.ofFin j)) = 0 ∧
    ¬ ElementaryEightModule.maskHas (ElementaryEightModule.regularRows i).mask (intervalWord i) ∧
    ∀ g : Fin 8, ElementaryEightModule.maskHas (ElementaryEightModule.regularRows i).mask
      (ElementaryEightModule.displacement (BitVec.ofFin g) (intervalWord i)) := by
  decide +kernel

/-- The regular lower subspace of order at most eight admits a new even word
whose displacements all lie in that subspace. -/
theorem regular45_tiny_even_interval (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3)
    (hc : Function.Surjective c) (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (A : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (hA : Stable E.blockPerm.range A)
    (hcard : Nat.card A ≤ 8) :
    A ≤ evenSpace (Fin 8) ∧ ∃ s ∈ evenSpace (Fin 8), s ∉ A ∧
      ∀ g : E.blockPerm.range, shift g s + s ∈ A := by
  let L := elementaryEightLabelMap e
  let A' := A.map L.toLinearMap
  have hA' := elementaryEightLabelMap_stable e c hc he hA
  obtain ⟨i,hi⟩ := ElementaryEightModule.regular_submodule_row A' hA'
  have hsize : (ElementaryEightModule.maskFinset (ElementaryEightModule.regularRows i).mask).card ≤ 8 :=
    (ElementaryEightModule.card_mask_matches hi).trans_le
      ((Nat.card_congr (L.submoduleMap A).toEquiv).symm.trans_le hcard)
  obtain ⟨hpar,hparS,houtside,hshift⟩ := intervalWord_check i hsize
  let s := L.symm (ElementaryEightModule.decode (intervalWord i))
  have hsum (w : Fin 8 → ZMod 2) : ∑ j : Fin 8, L w (BitVec.ofFin j) = ∑ j, w j :=
    Fintype.sum_equiv (BitVec.equivFin.toEquiv.symm.trans e.symm) _ _ (fun _ => rfl)
  have hmem (w : Fin 8 → ZMod 2) : L w ∈ A' ↔ w ∈ A := by
    constructor
    · rintro ⟨v,hv,h⟩
      exact L.injective h ▸ hv
    · exact fun h => Submodule.mem_map_of_mem h
  refine ⟨?_, s, ?_, ?_, ?_⟩
  · intro w hw
    rw [mem_evenSpace,← hsum w]
    let word := ElementaryEightModule.encode (L w)
    have hword := (hi word).mpr (by rw [ElementaryEightModule.decode_encode]; exact (hmem w).mpr hw)
    have hp : ∑ j : Fin 8, ElementaryEightModule.decode word (BitVec.ofFin j) = 0 :=
      hpar word.toFin hword
    rw [show word = ElementaryEightModule.encode (L w) from rfl,ElementaryEightModule.decode_encode] at hp
    exact hp
  · rw [mem_evenSpace,← hsum s]
    simpa only [s,LinearEquiv.apply_symm_apply] using hparS
  · intro hs
    exact houtside ((hi _).mpr (by simpa only [s,LinearEquiv.apply_symm_apply] using (hmem s).mpr hs))
  · intro g
    apply (hmem _).mp
    have hh : ElementaryEightModule.maskHas (ElementaryEightModule.regularRows i).mask
        (ElementaryEightModule.displacement (c g⁻¹) (intervalWord i)) := hshift (c g⁻¹).toFin
    have hd := (hi _).mp hh
    rw [ElementaryEightModule.decode_displacement] at hd
    rw [map_add,elementaryEightLabelMap_shift e c he]
    change (fun j => L s (c g⁻¹ ^^^ j)) + L s ∈ A'
    rw [show L s = ElementaryEightModule.decode (intervalWord i) from L.apply_symm_apply _]
    exact hd

end Erdos1162.CyclicBlockCoordinates
