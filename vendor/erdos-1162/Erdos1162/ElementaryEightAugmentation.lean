module

public import Erdos1162.ElementaryEightModuleSeeds
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Augmentation of stable submodules on eight labels

For a submodule `B` of `BitVec 3 → ℤ/2`, `augmentation B` is spanned by the differences
`v(g ⊕ ·) + v` for `v ∈ B` and all XOR translations `g`. On a row whose mask represents `B`, a
passing `lowHeadCheck` certifies `|B| < 8 |augmentation B|` (`lowHeadCheck_sound`). If the row also
passes `SeedRow.check`, a passing `annihilatorCheck` certifies that the corresponding dot-product
functional vanishes on `augmentation B` (`annihilatorCheck_sound`).
-/

@[expose] public section

open scoped BigOperators

namespace Erdos1162.ElementaryEightModule

/-- The augmentation submodule is spanned by the displacement of each vector
under each translation. Addition and subtraction agree over the binary field. -/
def augmentation (B : Submodule (ZMod 2) (BitVec 3 → ZMod 2)) :
    Submodule (ZMod 2) (BitVec 3 → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun q : BitVec 3 × B =>
    fun i => q.2.val (q.1 ^^^ i) + q.2.val i)

def displacement (g : BitVec 3) (w : Word) : Word := shift g w ^^^ w

theorem decode_displacement (g : BitVec 3) (w : Word) :
    decode (displacement g w) = fun i => decode w (g ^^^ i) + decode w i := by
  rw [displacement,decode_xor,decode_shift]
  rfl

theorem decode_injective : Function.Injective decode := by
  have hs : Function.Injective bitScalar := by
    show ∀ (x y : Bool), bitScalar x = bitScalar y → x = y
    decide +kernel
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  apply hs
  have hi' : (BitVec.ofNat 3 i).toNat = i := by simp [Nat.mod_eq_of_lt hi]
  simpa [decode,hi'] using congrFun h (BitVec.ofNat 3 i)

def allWordsEmbedding : Fin 256 ↪ Word where
  toFun i := BitVec.ofNat 8 i.val
  inj' := by
    intro x y he
    apply Fin.ext
    have h := congrArg BitVec.toNat he
    simpa [Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using h

def maskFinset (m : Mask) : Finset Word :=
  (Finset.univ.map allWordsEmbedding).filter (fun w => maskHas m w)

@[simp] theorem mem_maskFinset (m : Mask) (w : Word) : w ∈ maskFinset m ↔ maskHas m w := by
  rw [maskFinset,Finset.mem_filter]
  refine ⟨And.right,fun hw => ⟨?_,hw⟩⟩
  exact Finset.mem_map.mpr ⟨⟨w.toNat,w.isLt⟩,Finset.mem_univ _,by simp [allWordsEmbedding]⟩

theorem card_mask_matches {m : Mask} {B : Submodule K V}
    (h : ∀ w, maskHas m w ↔ decode w ∈ B) : (maskFinset m).card = Nat.card B := by
  let f : ↥(maskFinset m) → B := fun w => ⟨decode w.val,(h _).mp (mem_maskFinset _ _ |>.mp w.property)⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b eq => Subtype.ext (decode_injective (congrArg Subtype.val eq)),?_⟩
    intro b
    have hm := (h (encode b.val)).mpr (by simpa only [decode_encode] using b.property)
    exact ⟨⟨encode b.val,(mem_maskFinset _ _).mpr hm⟩,Subtype.ext (decode_encode _)⟩
  have hcard := Nat.card_eq_of_bijective f hf
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at hcard
  exact hcard

def lowerAugMask (gens : List (BitVec 3 × Word)) : Mask :=
  pack (xorSums (gens.map fun p => displacement p.1 p.2))

def lowHeadCheck (r : SeedRow) (gens : List (BitVec 3 × Word)) : Bool :=
  gens.all (fun p => maskHas r.mask p.2) &&
    decide ((maskFinset r.mask).card < 8*(maskFinset (lowerAugMask gens)).card)

theorem lowHeadCheck_sound (r : SeedRow) (gens : List (BitVec 3 × Word))
    (hc : lowHeadCheck r gens = true) {B : Submodule K V}
    (hmatch : ∀ w, maskHas r.mask w ↔ decode w ∈ B) : Nat.card B < 8*Nat.card (augmentation B) := by
  simp only [lowHeadCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hmem (w : Word) (hw : w ∈ maskFinset (lowerAugMask gens)) : decode w ∈ augmentation B := by
    rw [mem_maskFinset,lowerAugMask,maskHas_pack] at hw
    apply xorSums_sound _ _ w hw
    intro v hv
    obtain ⟨⟨g,y⟩,hy,rfl⟩ := List.mem_map.mp hv
    have hyB : decode y ∈ B := (hmatch y).mp (List.all_eq_true.mp hc.1 (g,y) hy)
    rw [decode_displacement]
    exact Submodule.subset_span (Set.mem_range_self (g,(⟨decode y,hyB⟩ : B)))
  let f : ↥(maskFinset (lowerAugMask gens)) → augmentation B := fun x => ⟨decode x.val,hmem x.val x.property⟩
  let : Finite Word := Finite.of_injective BitVec.toFin (fun _ _ h => BitVec.eq_of_toNat_eq (congrArg Fin.val h))
  let : Finite V := Finite.of_injective encode (Function.LeftInverse.injective decode_encode)
  have hinj : Function.Injective f := fun a b e => Subtype.ext (decode_injective (congrArg Subtype.val e))
  have h := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at h
  rw [← card_mask_matches hmatch]
  omega

/-- The dot product with a binary word is a linear functional on the module. -/
def dot (w : Word) : V →ₗ[K] K where
  toFun v := ∑ i : Fin 8, decode w (BitVec.ofNat 3 i.val) * v (BitVec.ofNat 3 i.val)
  map_add' x y := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a v := by
    change (∑ i : Fin 8, decode w (BitVec.ofNat 3 i.val) * (a * v (BitVec.ofNat 3 i.val))) =
      a * ∑ i : Fin 8, decode w (BitVec.ofNat 3 i.val) * v (BitVec.ofNat 3 i.val)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_left_comm ..

def displacementLinear (g : BitVec 3) : V →ₗ[K] V where
  toFun v i := v (g ^^^ i) + v i
  map_add' x y := by ext i; simp [add_add_add_comm]
  map_smul' a v := by ext i; simp [mul_add]

def annihilatorCheck (r : SeedRow) (w : Word) : Bool :=
  (List.finRange 8).all fun g => r.basis.all fun p =>
    decide (dot w (decode (displacement (BitVec.ofNat 3 g.val) p.1)) = 0)

theorem annihilatorCheck_sound (r : SeedRow) (w : Word) (hr : r.check = true)
    (hc : annihilatorCheck r w = true) {B : Submodule K V}
    (hmatch : ∀ a, maskHas r.mask a ↔ decode a ∈ B) : augmentation B ≤ (dot w).ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨g,b⟩,rfl⟩
  let f := (dot w).comp (displacementLinear g)
  let a := encode b.val
  have ha : decode a ∈ B := by simp [a,decode_encode]
  have hm : a ∈ r.words := by
    rw [← maskHas_pack, r.check_words hr]
    exact (hmatch a).mpr ha
  have hk : decode a ∈ f.ker := by
    apply xorSums_sound _ _ a hm
    intro v hv
    obtain ⟨⟨x,c⟩,hx,rfl⟩ := List.mem_map.mp hv
    have h := List.all_eq_true.mp hc ⟨g.toNat,g.isLt⟩ (List.mem_finRange _)
    have hl := of_decide_eq_true (List.all_eq_true.mp h (x,c) hx)
    simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq,decode_displacement] at hl
    exact hl
  change dot w (fun i => b.val (g ^^^ i) + b.val i) = 0
  have hfa : dot w (fun i => (decode a) (g ^^^ i) + (decode a) i) = 0 := hk
  simpa only [a,decode_encode] using hfa

end Erdos1162.ElementaryEightModule
