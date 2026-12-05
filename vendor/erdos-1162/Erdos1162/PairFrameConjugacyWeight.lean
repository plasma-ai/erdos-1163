module

public import Erdos1162.BinaryColouringWeight
public import Erdos1162.CyclicBlockCoordinateExistence
public import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.Tactic.Ring

/-!
# Conjugacy class bounds from pair colouring weights

For a surjection `p : G → T` of finite groups, suppose each `x ∈ G` commutes with at most `W(p x)`
elements of the kernel. Then `card_conjClasses_le_sum_kernel_weights` bounds the number of conjugacy
classes of `G` by `∑_t W t`. For cyclic block coordinates of modulus two,
`card_conjClasses_le_pair_colouring_mass` bounds the class count of `U` by the sum, over
permutations in the block image, of the number of binary colourings of the entire label set that are
invariant under that permutation.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv
open scoped BigOperators

namespace Erdos1162

/-- Bound the conjugacy classes by summing the uniform sizes of the
commuting kernel partners over the quotient. -/
theorem card_conjClasses_le_sum_kernel_weights {G T : Type*} [Group G] [Group T]
    [Finite G] [Finite T] (p : G →* T) (hp : Function.Surjective p) (W : T → ℕ)
    (hW : ∀ x : G, Nat.card {k : p.ker // Commute x (k : G)} ≤ W (p x)) :
    Nat.card (ConjClasses G) ≤ ∑ t ∈ @Finset.univ T (Fintype.ofFinite T), W t := by
  classical
  let : Fintype G := Fintype.ofFinite _
  let : Fintype T := Fintype.ofFinite _
  have hc (x : G) : Nat.card {y : G // Commute x y} ≤ Nat.card T * W (p x) := by
    let C := Subgroup.centralizer ({x} : Set G)
    let q := p.comp C.subtype
    let e : {y : G // Commute x y} ≃ C := Equiv.subtypeEquivRight fun y =>
      ⟨fun hy => Subgroup.mem_centralizer_singleton_iff.mpr hy.symm,
        fun hy => (Subgroup.mem_centralizer_singleton_iff.mp hy).symm⟩
    let f (a : q.ker) : {k : p.ker // Commute x (k : G)} :=
      ⟨⟨a.val.val,a.property⟩,(Subgroup.mem_centralizer_singleton_iff.mp a.val.property).symm⟩
    have hf : Function.Injective f := fun a b h => Subtype.ext (Subtype.ext
      (congrArg (fun k : {k : p.ker // Commute x (k : G)} => (k.val : G)) h))
    have hk := (Nat.card_le_card_of_injective f hf).trans (hW x)
    rw [Nat.card_congr e,← Subgroup.card_ker_mul_card_range q,mul_comm (Nat.card T)]
    exact Nat.mul_le_mul hk q.range.card_le_card_group
  have hs : (∑ x : G, W (p x)) = Nat.card p.ker * ∑ t : T, W t := by
    let (t : T) : Fintype {x : G // p x = t} := Fintype.ofFinite _
    let a := Equiv.sigmaFiberEquiv (fun x : G => p x)
    have he : (∑ z : Σ t : T, {x : G // p x = t}, W z.1) = ∑ x : G, W (p x) :=
      Fintype.sum_equiv a _ _ (fun z => congrArg W z.2.property.symm)
    rw [← he,Fintype.sum_sigma,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    change (∑ _ : {x : G // p x = t}, W t) = Nat.card p.ker * W t
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
    exact congrArg (fun z : ℕ => z * W t) (Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective hp t))
  have hcp := Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun a b : G => Commute a b))
  rw [card_comm_eq_card_conjClasses_mul_card,Nat.card_sigma] at hcp
  have hG := Subgroup.card_ker_mul_card_of_surjective hp
  have hbound : Nat.card (ConjClasses G) * Nat.card G ≤ (∑ t : T, W t) * Nat.card G := by
    calc
      _ ≤ ∑ x : G, Nat.card T * W (p x) :=
        hcp.le.trans (Finset.sum_le_sum (fun x _ => hc x))
      _ = _ := by rw [← Finset.mul_sum,hs,← hG]; ring
  exact Nat.le_of_mul_le_mul_right hbound (Nat.card_pos (α := G))

namespace CyclicBlockCoordinates

/-- A commuting kernel element gives a fixed colouring of the original
pair labels. Summing those weights bounds the number of conjugacy classes. -/
theorem card_conjClasses_le_pair_colouring_mass {X I : Type*} [Finite X] [Finite I]
    {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I) :
    Nat.card (ConjClasses U) ≤ BinaryColouringWeight.mass (fun t : F.blockPerm.range => t.val) := by
  classical
  let p := F.blockPerm.rangeRestrict
  let W (t : F.blockPerm.range) := Nat.card (BinaryColouringWeight.Fixed t.val)
  let c : ZMod 2 ≃ Bool := Fintype.equivOfCardEq (by simp [ZMod.card])
  have hW (x : U) : Nat.card {k : p.ker // Commute x (k : U)} ≤ W (p x) := by
    have hker : p.ker = F.blockKernel := MonoidHom.ker_rangeRestrict F.blockPerm
    let base (a : {k : p.ker // Commute x (k : U)}) : F.blockKernel := ⟨a.val.val,hker ▸ a.val.property⟩
    let encode (a : {k : p.ker // Commute x (k : U)}) : BinaryColouringWeight.Fixed (p x).val :=
      ⟨fun i => c (F.displacement (base a) i),fun i => by
        have hc : MulAut.conjNormal x (base a) = base a := by
          apply Subtype.ext
          change x * a.val.val * x⁻¹ = a.val.val
          rw [a.property.eq,mul_assoc,mul_inv_cancel,mul_one]
        have hb : F.displacement (MulAut.conjNormal x (base a) : U) (F.blockPerm x i) =
            F.displacement (base a) ((F.blockPerm x)⁻¹ (F.blockPerm x i)) := by
          rw [MulAut.conjNormal_apply]; exact F.displacement_conj x (base a).2 _
        rw [hc,Equiv.Perm.inv_def,Equiv.symm_apply_apply] at hb
        exact congrArg c hb⟩
    apply Nat.card_le_card_of_injective encode
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    have he : base a = base b := F.displacementVector_injective (congrArg Multiplicative.ofAdd (funext
      (fun i => c.injective (congrArg (fun z : BinaryColouringWeight.Fixed (p x).val => z.val i) h))))
    exact congrArg (fun k : F.blockKernel => (k : U)) he
  let : Fintype F.blockPerm.range := Fintype.ofFinite _
  rw [BinaryColouringWeight.mass_eq_sum]
  exact card_conjClasses_le_sum_kernel_weights p F.blockPerm.rangeRestrict_surjective W hW

end CyclicBlockCoordinates
end Erdos1162
