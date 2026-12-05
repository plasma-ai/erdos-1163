module

public import Erdos1162.QuadraticRelationSurjections
public import Erdos1162.QuadraticRelationIncidence
public import Erdos1162.SubspaceCount
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Counting relation subspaces of binary products

For a binary subspace `L ≤ V × W`, the dimensions of its pure left part and right projection add to
`dim L` (`finrank_binaryProductRelation_eq`). With pure left part and right projection `B` both
prescribed, there are at most `2^(dim V * dim B)` choices for `L` in finite spaces
(`card_binaryProductRelationFibre_le`). Summing gives upper bounds when both ranks are prescribed
(`card_binaryProductRelations_atRanks_le`) or only the projected rank is prescribed
(`card_binaryProductRelations_atRightRank_le`).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1162

section Spaces

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W]

/-- The subspace of pure left coordinates in a relation subspace. -/
def binaryProductPureLeft (L : Submodule (ZMod 2) (V × W)) :
    Submodule (ZMod 2) V :=
  L.comap (LinearMap.inl (ZMod 2) V W)

/-- The actual right projection of a relation subspace. -/
def binaryProductProjectRight (L : Submodule (ZMod 2) (V × W)) :
    Submodule (ZMod 2) W :=
  L.map (LinearMap.snd (ZMod 2) V W)

variable [Finite V] [Finite W]

/-- The dimensions of the pure left subspace and the right projection
account for the whole relation subspace. -/
theorem finrank_binaryProductRelation_eq (L : Submodule (ZMod 2) (V × W)) :
    Module.finrank (ZMod 2) L =
      Module.finrank (ZMod 2) (binaryProductPureLeft L) +
        Module.finrank (ZMod 2) (binaryProductProjectRight L) := by
  let p := (LinearMap.snd (ZMod 2) V W).domRestrict L
  have hp : p.range = binaryProductProjectRight L := LinearMap.range_domRestrict _ _
  let e : binaryProductPureLeft L ≃ₗ[ZMod 2] p.ker :=
    { toFun := fun x => ⟨⟨(x.val,0),x.property⟩, rfl⟩
      invFun := fun z => ⟨z.val.val.1, by
        have hz : z.val.val.2 = 0 := z.property
        have he : z.val.val = (z.val.val.1, 0) := Prod.ext rfl hz
        exact he ▸ z.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun z => by
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext rfl (show z.val.val.2 = 0 from z.property).symm
      map_add' := fun _ _ => Subtype.ext (Subtype.ext (Prod.ext rfl (by simp)))
      map_smul' := fun _ _ => Subtype.ext (Subtype.ext (Prod.ext rfl (by simp))) }
  have h := p.finrank_range_add_finrank_ker
  rw [hp, ← e.finrank_eq, add_comm] at h
  exact h.symm

/-- With both the pure left subspace and the right projection prescribed,
a relation subspace is determined by the left component of one linear section. -/
theorem card_binaryProductRelationFibre_le (A : Submodule (ZMod 2) V)
    (B : Submodule (ZMod 2) W) :
    Nat.card {L : Submodule (ZMod 2) (V × W) //
      binaryProductPureLeft L = A ∧ binaryProductProjectRight L = B} ≤
        2 ^ (Module.finrank (ZMod 2) V * Module.finrank (ZMod 2) B) := by
  classical
  let X := {L : Submodule (ZMod 2) (V × W) //
    binaryProductPureLeft L = A ∧ binaryProductProjectRight L = B}
  let p (L : X) : L.val →ₗ[ZMod 2] B :=
    ((LinearMap.snd (ZMod 2) V W).domRestrict L.val).codRestrict B fun x =>
      by
        have hx : x.val.2 ∈ binaryProductProjectRight L.val :=
          Submodule.mem_map_of_mem (f := LinearMap.snd (ZMod 2) V W) x.property
        exact Eq.mp (congrArg (fun S : Submodule (ZMod 2) W => x.val.2 ∈ S) L.property.2) hx
  have hp (L : X) : Function.Surjective (p L) := by
    intro b
    have hb : b.val ∈ binaryProductProjectRight L.val := L.property.2.symm ▸ b.property
    obtain ⟨x,hx,he⟩ := Submodule.mem_map.mp hb
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  have hs (L : X) : ∃ s : B →ₗ[ZMod 2] L.val, (p L).comp s = LinearMap.id :=
    (p L).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (hp L))
  choose s hs using hs
  let code (L : X) : B →ₗ[ZMod 2] V :=
    (LinearMap.fst (ZMod 2) V W).comp (L.val.subtype.comp (s L))
  have hsection (L : X) (y : B) : (code L y,y.val) ∈ L.val := by
    have hy := congrArg Subtype.val (LinearMap.congr_fun (hs L) y)
    have he : (s L y).val = (code L y,y.val) := Prod.ext rfl hy
    exact he ▸ (s L y).property
  have recover (L : X) (v : V) (w : W) :
      (v,w) ∈ L.val ↔ ∃ h : w ∈ B, v - code L ⟨w,h⟩ ∈ A := by
    constructor
    · intro h
      have hw : w ∈ B := by
        rw [← L.property.2]
        exact Submodule.mem_map_of_mem (f := LinearMap.snd (ZMod 2) V W) h
      refine ⟨hw,?_⟩
      have hsub := L.val.sub_mem h (hsection L ⟨w,hw⟩)
      rw [Prod.mk_sub_mk, sub_self] at hsub
      exact L.property.1 ▸
        (show v - code L ⟨w,hw⟩ ∈ binaryProductPureLeft L.val from hsub)
    · rintro ⟨hw,h⟩
      have hleft : (v - code L ⟨w,hw⟩,0) ∈ L.val :=
        (show v - code L ⟨w,hw⟩ ∈ binaryProductPureLeft L.val from L.property.1.symm ▸ h)
      simpa only [Prod.mk_add_mk,sub_add_cancel,zero_add] using
        L.val.add_mem hleft (hsection L ⟨w,hw⟩)
  have hinj : Function.Injective code := by
    intro L K h
    apply Subtype.ext
    ext z
    rcases z with ⟨v,w⟩
    rw [recover L v w,recover K v w,h]
  let : Finite (B →ₗ[ZMod 2] V) :=
    Finite.of_injective (fun f : B →ₗ[ZMod 2] V => (f : B → V)) DFunLike.coe_injective
  apply (Nat.card_le_card_of_injective code hinj).trans
  rw [natCard_linearMap, Nat.mul_comm]

end Spaces

private theorem card_binaryProductRelations_rank_le (a j : ℕ) (ι : Type*) [Fintype ι]
    (P : Submodule (ZMod 2) (Fin a → ZMod 2) → Prop) :
    Nat.card {L : Submodule (ZMod 2) ((Fin a → ZMod 2) × (ι → ZMod 2)) //
      P (binaryProductPureLeft L) ∧ Module.finrank (ZMod 2) (binaryProductProjectRight L) = j} ≤
      Nat.card {A // P A} * binaryRankCount (Fintype.card ι) j * 2^(a*j) := by
  classical
  let V := Fin a → ZMod 2
  let W := ι → ZMod 2
  let X := {L : Submodule (ZMod 2) (V × W) //
    P (binaryProductPureLeft L) ∧ Module.finrank (ZMod 2) (binaryProductProjectRight L) = j}
  let A := {A : Submodule (ZMod 2) V // P A}
  let B := {B : Submodule (ZMod 2) W // Module.finrank (ZMod 2) B = j}
  let fibre (A : A) (B : B) := {L : Submodule (ZMod 2) (V × W) //
    binaryProductPureLeft L = A.val ∧ binaryProductProjectRight L = B.val}
  let code (L : X) : Σ A : A, Σ B : B, fibre A B :=
    ⟨⟨binaryProductPureLeft L.val,L.property.1⟩,
      ⟨binaryProductProjectRight L.val,L.property.2⟩,L.val,rfl,rfl⟩
  have hinj : Function.Injective code := fun _ _ h =>
    Subtype.ext (congrArg (fun x : Σ A : A, Σ B : B, fibre A B => x.2.2.val) h)
  let : Fintype A := Fintype.ofFinite _
  let : Fintype B := Fintype.ofFinite _
  have hf (A : A) (B : B) : Nat.card (fibre A B) ≤ 2^(a*j) := by
    have h := card_binaryProductRelationFibre_le A.val B.val
    rw [B.property,show Module.finrank (ZMod 2) V = a from Module.finrank_fin_fun (ZMod 2)] at h
    exact h
  apply (Nat.card_le_card_of_injective code hinj).trans
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ A : A, ∑ B : B, (2^(a*j):ℕ) := by
      apply Finset.sum_le_sum
      intro A _
      rw [Nat.card_sigma]
      exact Finset.sum_le_sum fun B _ => hf A B
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      change Fintype.card A * (Fintype.card B * 2^(a*j)) =
        Nat.card A * binaryRankCount (Fintype.card ι) j * 2^(a*j)
      rw [← Nat.card_eq_fintype_card (α := A), ← Nat.card_eq_fintype_card (α := B),
        show Nat.card B = binaryRankCount (Fintype.card ι) j from
          natCard_finrank_eq_binaryRankCount (ι := ι) j,
        mul_assoc]

/-- Count relation subspaces at prescribed pure and projected ranks. -/
theorem card_binaryProductRelations_atRanks_le (a c t j : ℕ) :
    Nat.card {L : Submodule (ZMod 2) ((Fin a → ZMod 2) × (Fin c → ZMod 2)) //
      Module.finrank (ZMod 2) (binaryProductPureLeft L) = t ∧
        Module.finrank (ZMod 2) (binaryProductProjectRight L) = j} ≤
      binaryRankCount a t * binaryRankCount c j * 2^(a*j) := by
  have h := card_binaryProductRelations_rank_le a j (Fin c)
    (fun A => Module.finrank (ZMod 2) A = t)
  rw [Fintype.card_fin] at h
  change _ ≤ binaryRankCount a t * binaryRankCount c j * 2^(a*j) at h
  exact h

/-- Count relation subspaces for any finite right coordinate set at a
prescribed projected rank, allowing every pure left subspace. -/
theorem card_binaryProductRelations_atRightRank_le_fintype (a j : ℕ) (ι : Type*) [Fintype ι] :
    Nat.card {L : Submodule (ZMod 2) ((Fin a → ZMod 2) × (ι → ZMod 2)) //
      Module.finrank (ZMod 2) (binaryProductProjectRight L) = j} ≤
      Nat.card (Submodule (ZMod 2) (Fin a → ZMod 2)) * binaryRankCount (Fintype.card ι) j *
        2^(a*j) := by
  simpa only [true_and, Nat.card_subtype_true] using
    card_binaryProductRelations_rank_le a j ι (fun _ => True)

/-- Count relation subspaces with prescribed projected rank, allowing every
pure left subspace. -/
theorem card_binaryProductRelations_atRightRank_le (a c j : ℕ) :
    Nat.card {L : Submodule (ZMod 2) ((Fin a → ZMod 2) × (Fin c → ZMod 2)) //
      Module.finrank (ZMod 2) (binaryProductProjectRight L) = j} ≤
      Nat.card (Submodule (ZMod 2) (Fin a → ZMod 2)) * binaryRankCount c j * 2^(a*j) := by
  simpa only [Fintype.card_fin] using
    (card_binaryProductRelations_atRightRank_le_fintype a j (Fin c))

/-- info: 'Erdos1162.card_binaryProductRelations_atRightRank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_binaryProductRelations_atRightRank_le

end Erdos1162
