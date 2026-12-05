module

public import Erdos1162.ElementaryEightKernelBound
public import Erdos1162.RelativeBurnsideSaturation
import Mathlib.Tactic

/-!
# Binary augmentation and relative denominators of pair kernels

Defines `binaryAugmentation` as the span of differences between vectors and their translates. In
binary pair coordinates, kernel elements square to one, and mixed commutators give differences of
top translates. For a subgroup normal in the acting group and contained in the pair kernel, the flip
space of its relative Burnside denominator equals the augmentation of its flip space
(`normalSpace_relativeDenominator_eq_augmentation`).
-/

@[expose] public section

open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162

open BinaryPermutationGeneration

/-- The subspace spanned by differences of translates of vectors in a stable binary module. -/
def binaryAugmentation (K : Type*) {I : Type*} [Group K] [MulAction K I]
    (M : Submodule (ZMod 2) (I → ZMod 2)) : Submodule (ZMod 2) (I → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun p : K × M => shift p.1 p.2.val + p.2.val)

private theorem shift_comp {K I : Type*} [Group K] [MulAction K I]
    (g h : K) (v : I → ZMod 2) : shift g (shift h v) = shift (g*h) v := by
  funext x
  simp only [shift_apply,mul_inv_rev,mul_smul]

private theorem binaryAugmentation_stable {K I : Type*} [Group K] [MulAction K I]
    {M : Submodule (ZMod 2) (I → ZMod 2)} (hM : Stable K M) : Stable K (binaryAugmentation K M) := by
  intro g v hv
  let A := binaryAugmentation K M
  change v ∈ Submodule.span (ZMod 2) (Set.range fun p : K × M => shift p.1 p.2.val + p.2.val) at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨h,m⟩,rfl⟩ := hx
    change shift g (shift h m.val + m.val) ∈ A
    rw [map_add]
    let w : M := ⟨shift g m.val,hM g _ m.property⟩
    apply Submodule.subset_span
    refine ⟨⟨g*h*g⁻¹,w⟩,?_⟩
    change shift (g*h*g⁻¹) (shift g m.val) + shift g m.val = _
    rw [shift_comp,shift_comp,inv_mul_cancel_right]
  | zero =>
    rw [map_zero]
    exact A.zero_mem
  | add x y _ _ hx hy =>
    rw [map_add]
    exact A.add_mem hx hy
  | smul a x _ hx =>
    rw [map_smul]
    exact A.smul_mem a hx

namespace CyclicBlockCoordinates

variable {X I : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

private theorem bits_conj_eq_shift (u : U) (k : F.blockKernel) :
    F.displacement (MulAut.conjNormal u k) = shift (F.blockPerm.rangeRestrict u) (F.displacement k) := by
  funext i
  change F.displacement (MulAut.conjNormal u k) i = F.displacement k ((F.blockPerm u)⁻¹ i)
  rw [MulAut.conjNormal_apply]
  exact F.displacement_conj u k.property i

private theorem bits_inv_eq (k : F.blockKernel) : F.displacement k⁻¹ = F.displacement k := by
  have h := congrArg Multiplicative.toAdd (map_inv F.displacementVector k)
  change F.displacement k⁻¹ = -(F.displacement k) at h
  rw [h]
  funext i
  change -(F.displacement k i) = F.displacement k i
  exact (show ∀ x : ZMod 2, -x=x by decide +kernel) _

/-- Each element acting trivially on the pair blocks has square one. -/
theorem bits_square_eq_one (k : F.blockKernel) : k^2 = 1 := by
  apply F.displacementVector_injective
  rw [map_pow,map_one]
  change (2 : ℕ) • (F.displacementVector k).toAdd = 0
  rw [← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_self, zero_smul]

/-- The ambient mixed commutator acts as a difference of actual top translates. -/
theorem bits_commutator_eq_top_difference (u : U) (k : F.blockKernel) :
    F.displacement (↑(MulAut.conjNormal u k * k⁻¹) : U) =
      shift (F.blockPerm.rangeRestrict u) (F.displacement k) + F.displacement k := by
  have h := congrArg Multiplicative.toAdd (map_mul F.displacementVector (MulAut.conjNormal u k) k⁻¹)
  change F.displacement (↑(MulAut.conjNormal u k*k⁻¹) : U) = F.displacement (MulAut.conjNormal u k) + F.displacement k⁻¹ at h
  rw [h,F.bits_conj_eq_shift,F.bits_inv_eq]

/-- The flip-space representation preserves the cardinality of the actual kernel subgroup. -/
theorem card_normalSpace_eq (B : Subgroup U) (hB : B ≤ F.blockKernel) :
    Nat.card (F.normalSpace B hB) = Nat.card B := by
  let f (k : B) : F.normalSpace B hB := ⟨F.displacement k.val,⟨k,rfl⟩⟩
  have hi : Function.Injective f := by
    intro a b he
    have h : F.displacement (⟨a.val,hB a.property⟩ : F.blockKernel) = F.displacement b.val :=
      congrArg Subtype.val he
    have he : (⟨a.val,hB a.property⟩ : F.blockKernel) = ⟨b.val,hB b.property⟩ :=
      F.displacementVector_injective (congrArg Multiplicative.ofAdd h)
    exact Subtype.ext (congrArg (fun x : F.blockKernel => x.val) he)
  have hs : Function.Surjective f := by
    rintro ⟨v,hv⟩
    change ∃ n : B, F.displacement n.val = v at hv
    obtain ⟨n,rfl⟩ := hv
    exact ⟨n,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm

/-- The flip space of a normal subgroup is stable under the actual top action. -/
theorem normalSpace_stable (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) :
    Stable F.blockPerm.range (F.normalSpace B hB) := by
  intro g v hv
  obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective g
  change ∃ n : B, F.displacement n.val = v at hv
  obtain ⟨n,rfl⟩ := hv
  let k : F.blockKernel := ⟨n.val,hB n.property⟩
  let gk : B := ⟨u*n.val*u⁻¹,(inferInstance : B.Normal).conj_mem n.val n.property u⟩
  exact ⟨gk,F.bits_conj_eq_shift u k⟩

/-- Inclusion of actual kernel subgroups gives inclusion of their flip spaces. -/
theorem normalSpace_mono {A B : Subgroup U} (hA : A ≤ F.blockKernel) (hB : B ≤ F.blockKernel)
    (h : A ≤ B) : F.normalSpace A hA ≤ F.normalSpace B hB := by
  rintro _ ⟨a,rfl⟩
  exact ⟨⟨a.val,h a.property⟩,rfl⟩

/-- The flip-space map reflects inclusion of actual kernel subgroups. -/
theorem le_of_normalSpace_le {A B : Subgroup U} (hA : A ≤ F.blockKernel) (hB : B ≤ F.blockKernel)
    (h : F.normalSpace A hA ≤ F.normalSpace B hB) : A ≤ B := by
  intro a ha
  let k : F.blockKernel := ⟨a,hA ha⟩
  have hk : F.displacement k ∈ F.normalSpace A hA := ⟨⟨a,ha⟩,rfl⟩
  obtain ⟨b,hb⟩ := h hk
  have he : (⟨b.val,hB b.property⟩ : F.blockKernel) = k :=
    F.displacementVector_injective (congrArg Multiplicative.ofAdd hb)
  have heab : b.val = a := congrArg (fun x : F.blockKernel => x.val) he
  rw [← heab]
  exact b.property

/-- The relative denominator of an actual pair-kernel subgroup corresponds
to the augmentation subspace for its actual top action. -/
theorem normalSpace_relativeDenominator_eq_augmentation (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) :
    F.normalSpace (relativeBurnsideDenominator B) ((relativeBurnsideDenominator_le B).trans hB) =
      binaryAugmentation F.blockPerm.range (F.normalSpace B hB) := by
  let M := F.normalSpace B hB
  let A := binaryAugmentation F.blockPerm.range M
  let D := relativeBurnsideDenominator B
  let hDker : D ≤ F.blockKernel := (relativeBurnsideDenominator_le B).trans hB
  have hA := binaryAugmentation_stable (F.normalSpace_stable B hB)
  let T : Subgroup F.blockKernel := A.toAddSubgroup.toSubgroup.comap F.displacementVector
  let C : Subgroup U := T.map F.blockKernel.subtype
  have : C.Normal := by
    refine ⟨?_⟩
    intro x hx u
    obtain ⟨k,hk,rfl⟩ := hx
    refine ⟨MulAut.conjNormal u k,?_,rfl⟩
    change F.displacement (MulAut.conjNormal u k) ∈ A
    rw [F.bits_conj_eq_shift]
    exact hA _ _ hk
  have hDC : D ≤ C := by
    apply Subgroup.normalClosure_le_normal
    rintro _ (⟨⟨u,n⟩,rfl⟩ | ⟨n,rfl⟩)
    · let k : F.blockKernel := ⟨n.val,hB n.property⟩
      refine ⟨MulAut.conjNormal u k*k⁻¹,?_,rfl⟩
      change F.displacement (↑(MulAut.conjNormal u k * k⁻¹) : U) ∈ A
      rw [F.bits_commutator_eq_top_difference]
      exact Submodule.subset_span ⟨⟨F.blockPerm.rangeRestrict u,⟨F.displacement k,⟨n,rfl⟩⟩⟩,rfl⟩
    · let k : F.blockKernel := ⟨n.val,hB n.property⟩
      have h : n.val^2 = 1 := congrArg Subtype.val (F.bits_square_eq_one k)
      change n.val^2 ∈ C
      rw [h]
      exact C.one_mem
  change F.normalSpace D hDker = A
  apply le_antisymm
  · rintro v ⟨k,rfl⟩
    obtain ⟨t,ht,he⟩ := hDC k.property
    have he' : t = (⟨k.val,hDker k.property⟩ : F.blockKernel) := Subtype.ext he
    change F.displacement t ∈ A at ht
    change F.displacement (⟨k.val,hDker k.property⟩ : F.blockKernel) ∈ A
    rw [← he']
    exact ht
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨t,b⟩,rfl⟩
    obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective t
    have hb := b.property
    change ∃ n : B, F.displacement n.val = b.val at hb
    obtain ⟨n,hn⟩ := hb
    let k : F.blockKernel := ⟨n.val,hB n.property⟩
    let a : D := ⟨⁅u,n.val⁆,Subgroup.subset_normalClosure (Or.inl ⟨⟨u,n⟩,rfl⟩)⟩
    refine ⟨a,?_⟩
    have he : (⟨a.val,hDker a.property⟩ : F.blockKernel) = MulAut.conjNormal u k*k⁻¹ := by
      apply Subtype.ext
      rfl
    change F.displacement (⟨a.val,hDker a.property⟩ : F.blockKernel) =
      shift (F.blockPerm.rangeRestrict u) b.val + b.val
    rw [he,F.bits_commutator_eq_top_difference]
    change F.displacement k = b.val at hn
    rw [hn]

/-- info: 'Erdos1162.CyclicBlockCoordinates.normalSpace_relativeDenominator_eq_augmentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalSpace_relativeDenominator_eq_augmentation

end CyclicBlockCoordinates

end Erdos1162
