module

public import Erdos1162.BinaryExtraspecialStabilizers
public import Erdos1162.BinaryKernelAugmentation
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Quotient centers bounded by kernel and top axes

For a kernel space `K` and a normal subgroup's axis `A`, defines `fixedAxis` (kernel vectors fixed
by the top modulo `A`), `topAxis` (top elements acting trivially on `K` modulo `A`) and
`centralTopAxis`. Over the extraspecial eight-block top, `normalF_center_axis_capacities` bounds
`|Z(U/N)| · |N|` by the product of the fixed-axis and top-axis counts, and by the fixed-axis and
central-top-axis counts when `N` lies in the block kernel.
-/

@[expose] public section

set_option autoImplicit false

open Equiv
open scoped commutatorElement

namespace Erdos1162

namespace ExtraspecialBinaryModule

open BinaryPermutationGeneration

/-- The kernel vectors fixed by the top action modulo the normal's kernel axis. -/
def fixedAxis (K A : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (v : Fin 8 → ZMod 2) : Prop :=
  v ∈ K ∧ ∀ g : ExtraspecialBlock.finBlock, shift g⁻¹ v + v ∈ A

/-- The top permutations whose action on the kernel is trivial modulo the normal's axis. -/
def topAxis (K A : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (g : ExtraspecialBlock.finBlock) : Prop :=
  ∀ v ∈ K, shift g⁻¹ v + v ∈ A

/-- The top permutations that also lie in the center of the original top group. -/
def centralTopAxis (K A : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (g : ExtraspecialBlock.finBlock) : Prop :=
  g ∈ Subgroup.center ExtraspecialBlock.finBlock ∧ topAxis K A g

end ExtraspecialBinaryModule

namespace CyclicBlockCoordinates

open BinaryPermutationGeneration ExtraspecialBinaryModule

variable {X : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

private abbrev centerPreimage (N : Subgroup U) [N.Normal] : Subgroup U :=
  (Subgroup.center (U ⧸ N)).comap (QuotientGroup.mk' N)

private theorem commutator_mem_denominator (N : Subgroup U) [N.Normal] {a b : U}
    (h : a ∈ centerPreimage N ∨ b ∈ centerPreimage N) : ⁅a,b⁆ ∈ N := by
  let q := QuotientGroup.mk' N
  have hcomm : q a * q b = q b * q a := by
    rcases h with ha | hb
    · exact (Subgroup.mem_center_iff.mp ha (q b)).symm
    · exact Subgroup.mem_center_iff.mp hb (q a)
  rw [← QuotientGroup.ker_mk' N,MonoidHom.mem_ker,map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.mpr hcomm

private theorem center_mul_card_eq_preimage_card (N : Subgroup U) [N.Normal] :
    Nat.card (Subgroup.center (U ⧸ N)) * Nat.card N = Nat.card (centerPreimage N) := by
  let q := QuotientGroup.mk' N
  let P := centerPreimage N
  have h := q.ker.relIndex_mul_card (K := P)
  rw [Subgroup.relIndex_ker,QuotientGroup.ker_mk'] at h
  have hN : N ≤ P := by
    intro n hn
    change q n ∈ Subgroup.center (U ⧸ N)
    have he : q n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
    rw [he]
    exact (Subgroup.center (U ⧸ N)).one_mem
  change Nat.card (P.map q) * Nat.card (N ⊓ P : Subgroup U) = Nat.card P at h
  rw [inf_eq_left.mpr hN] at h
  change Nat.card (((Subgroup.center (U ⧸ N)).comap q).map q) * Nat.card N = _ at h
  rwa [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N)] at h

private theorem shift_inv_eq_shift_of_top (g : ExtraspecialBlock.finBlock) (u : U)
    (hu : F.blockPerm u = g.val⁻¹) (v : Fin 8 → ZMod 2) :
    shift g⁻¹ v = shift (F.blockPerm.rangeRestrict u) v := by
  funext i
  change v (g.val i) = v ((F.blockPerm u)⁻¹ i)
  rw [hu,inv_inv]

private theorem mem_axis_of_commutator_mem (N : Subgroup U) (u : U) (k : F.blockKernel)
    (h : ⁅u,k.val⁆ ∈ N) :
    shift (F.blockPerm.rangeRestrict u) (F.displacement k) + F.displacement k ∈
      F.normalSpace (N ⊓ F.blockKernel) inf_le_right := by
  let d : F.blockKernel := MulAut.conjNormal u k * k⁻¹
  have hd : d.val ∈ N ⊓ F.blockKernel := ⟨h,d.property⟩
  rw [← F.bits_commutator_eq_top_difference]
  exact ⟨⟨d.val,hd⟩,rfl⟩

/-- The center of a literal quotient is bounded by the actual kernel and top
axes. When its denominator lies in the kernel, the top axis is central. -/
theorem normalF_center_axis_capacities (htop : F.blockPerm.range = ExtraspecialBlock.finBlock)
    (N : Subgroup U) [N.Normal] :
    let K := F.normalSpace F.blockKernel le_rfl
    let A := F.normalSpace (N ⊓ F.blockKernel) inf_le_right
    Nat.card (Subgroup.center (U ⧸ N)) * Nat.card N ≤
      Nat.card {v // fixedAxis K A v} * Nat.card {g // topAxis K A g} ∧
    (N ≤ F.blockKernel → Nat.card (Subgroup.center (U ⧸ N)) * Nat.card N ≤
      Nat.card {v // fixedAxis K A v} * Nat.card {g // centralTopAxis K A g}) := by
  intro K A
  let P := centerPreimage N
  have hcard := F.blockKernel.relIndex_mul_card (K := P)
  rw [Subgroup.relIndex_ker, mul_comm, ← center_mul_card_eq_preimage_card N] at hcard
  have hfixed : Nat.card (F.blockKernel ⊓ P : Subgroup U) ≤ Nat.card {v // fixedAxis K A v} := by
    let f (x : (F.blockKernel ⊓ P : Subgroup U)) : {v // fixedAxis K A v} := by
      let k : F.blockKernel := ⟨x.val,x.property.1⟩
      refine ⟨F.displacement k,⟨⟨k,rfl⟩,?_⟩⟩
      intro g
      have hg : g.val⁻¹ ∈ F.blockPerm.range := htop.symm ▸ ExtraspecialBlock.finBlock.inv_mem g.property
      obtain ⟨u,hu⟩ := hg
      rw [F.shift_inv_eq_shift_of_top g u hu]
      exact F.mem_axis_of_commutator_mem N u k
        (commutator_mem_denominator N (Or.inr x.property.2))
    refine Nat.card_le_card_of_injective f ?_
    intro a b he
    apply Subtype.ext
    have hv : F.displacement (⟨a.val,a.property.1⟩ : F.blockKernel) =
        F.displacement (⟨b.val,b.property.1⟩ : F.blockKernel) :=
      congrArg Subtype.val he
    exact congrArg (fun k : F.blockKernel => k.val) (F.displacementVector_injective (congrArg Multiplicative.ofAdd hv))
  let topImage (x : P.map F.blockPerm) : ExtraspecialBlock.finBlock :=
    ⟨x.val,htop ▸ Subgroup.map_le_range F.blockPerm P x.property⟩
  have htopAxis (x : P.map F.blockPerm) : topAxis K A (topImage x) := by
    intro v hv
    obtain ⟨k,rfl⟩ := hv
    obtain ⟨u,hu,he⟩ := x.property
    have hh : F.blockPerm u⁻¹ = (topImage x).val⁻¹ := by
      rw [map_inv,he]
    rw [F.shift_inv_eq_shift_of_top _ _ hh]
    exact F.mem_axis_of_commutator_mem N u⁻¹ k
      (commutator_mem_denominator N (Or.inl (P.inv_mem hu)))
  have hcentral (hN : N ≤ F.blockKernel) (x : P.map F.blockPerm) :
      topImage x ∈ Subgroup.center ExtraspecialBlock.finBlock := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    apply Subtype.ext
    obtain ⟨u,hu,he⟩ := x.property
    have hg : g.val ∈ F.blockPerm.range := htop.symm ▸ g.property
    obtain ⟨v,hv⟩ := hg
    change g.val * x.val = x.val * g.val
    rw [← he,← hv,← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
    exact MonoidHom.mem_ker.mp (hN (commutator_mem_denominator N (Or.inr hu)))
  constructor
  · have ht : Nat.card (P.map F.blockPerm) ≤ Nat.card {g // topAxis K A g} :=
      Nat.card_le_card_of_injective (fun x => ⟨topImage x,htopAxis x⟩)
        (fun _ _ he => Subtype.ext (congrArg (fun y => y.val.val) he))
    rw [← hcard]
    exact Nat.mul_le_mul hfixed ht
  · intro hN
    have ht : Nat.card (P.map F.blockPerm) ≤ Nat.card {g // centralTopAxis K A g} :=
      Nat.card_le_card_of_injective (fun x => ⟨topImage x,hcentral hN x,htopAxis x⟩)
        (fun _ _ he => Subtype.ext (congrArg (fun y => y.val.val) he))
    rw [← hcard]
    exact Nat.mul_le_mul hfixed ht

/-- info: 'Erdos1162.CyclicBlockCoordinates.normalF_center_axis_capacities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalF_center_axis_capacities

end CyclicBlockCoordinates

end Erdos1162
