module

public import Erdos1162.BinaryDegreeSixteenRankSixTop
public import Erdos1162.ElementaryEightCarryRows
public import Erdos1162.ElementaryEightDirections
public import Erdos1162.RegularEightSourceOrientation

/-!
# Source orientation for row 27 at rank six

Let `U` be a `2`-group of rank at least six with pair coordinates over a transitive elementary top
on eight blocks. If the flip space of the block kernel is row 27 in a regular label chart,
`exists_source_orientation_of_regular_rank_six_row27` gives three lifts whose block permutations are
the standard XOR directions `regularEightDirection i` and generate the top. One orientation vector
simultaneously moves the displacements of these three lifts into the flip space.
-/

@[expose] public section

open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open ElementaryEightCarry

/-- The three standard XOR directions on the eight regular labels. -/
def regularEightDirection (i : Fin 3) : BitVec 3 := BitVec.ofNat 3 (2^i.val)

private theorem regularEightDirection_ne_zero : ∀ i, regularEightDirection i ≠ 0 := by
  decide +kernel

private theorem regularEightDirection_injective : Function.Injective regularEightDirection := by
  unfold Function.Injective
  decide +kernel

private theorem regularEightDirection_spans : ∀ x : BitVec 3, ∃ a b d : Bool,
    ((if a then regularEightDirection 0 else 0) ^^^ (if b then regularEightDirection 1 else 0)) ^^^
      (if d then regularEightDirection 2 else 0) = x := by
  decide +kernel

private theorem exists_regular_eight_standard_lifts {X : Type} {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 (Fin 8)) (e : Fin 8 ≃ BitVec 3)
    (c : F.blockPerm.range → BitVec 3) (hc : Function.Surjective c)
    (he : ∀ g x, e (g • x) = c g ^^^ e x) :
    ∃ u : Fin 3 → U,
      (∀ i, c (F.blockPerm.rangeRestrict (u i)) = regularEightDirection i) ∧
      Subgroup.closure (Set.range fun i => F.blockPerm (u i)) = F.blockPerm.range := by
  choose u hu using fun i : Fin 3 => (hc.comp F.blockPerm.rangeRestrict_surjective) (regularEightDirection i)
  change ∀ i, c (F.blockPerm.rangeRestrict (u i)) = regularEightDirection i at hu
  have hci := injective_xor_actor e.injective he
  have h1 : c 1 = 0 := by
    simpa only [one_mul,BitVec.xor_self,BitVec.ofNat_eq_ofNat] using xor_actor_mul he 1 1
  let H := Subgroup.closure (Set.range fun i => F.blockPerm (u i))
  have hU (i : Fin 3) : F.blockPerm (u i) ∈ H := Subgroup.subset_closure (Set.mem_range_self i)
  refine ⟨u,hu,le_antisymm ((Subgroup.closure_le _).mpr ?_) ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨u i,rfl⟩
  · intro t ht
    let g : F.blockPerm.range := ⟨t,ht⟩
    obtain ⟨a,b,d,hbits⟩ := regularEightDirection_spans (c g)
    let f (i : Fin 3) (z : Bool) : F.blockPerm.range := if z then F.blockPerm.rangeRestrict (u i) else 1
    have hf (i : Fin 3) (z : Bool) : c (f i z) = if z then regularEightDirection i else 0 := by
      cases z <;> simp [f,h1,hu]
    have hm (i : Fin 3) (z : Bool) : (f i z).val ∈ H := by
      cases z
      · exact H.one_mem
      · exact hU i
    have hprod : f 0 a * f 1 b * f 2 d = g := hci (by
      rw [xor_actor_mul he (f 0 a * f 1 b),xor_actor_mul he (f 0 a),hf,hf,hf]
      exact hbits)
    have hp : (f 0 a * f 1 b * f 2 d).val ∈ H := H.mul_mem (H.mul_mem (hm 0 a) (hm 1 b)) (hm 2 d)
    have hg : (f 0 a * f 1 b * f 2 d).val = t := congrArg Subtype.val hprod
    exact hg ▸ hp

variable {X : Type} [Finite X] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 (Fin 8)) [IsPretransitive F.blockPerm.range (Fin 8)]

open ElementaryEightModule in
/-- For the literal row 27, rank six forces one simultaneous correction for
actual lifts of all three standard top generators. -/
theorem exists_source_orientation_of_regular_rank_six_row27
    (hU : IsPGroup 2 U) (hrank : 6 ≤ Group.rank U) (hsq : ∀ g : U, (F.blockPerm g)^2 = 1)
    (e : Fin 8 ≃ BitVec 3) (c : F.blockPerm.range → BitVec 3) (hc : Function.Surjective c)
    (he : ∀ g x, e (g • x) = c g ^^^ e x)
    (hrow : ∀ w, maskHas (regularRows 27).mask w ↔
      decode w ∈ (F.normalSpace F.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap) :
    ∃ (u : Fin 3 → U) (a : Fin 8 → ZMod 2),
      (∀ i, c (F.blockPerm.rangeRestrict (u i)) = regularEightDirection i) ∧
      Subgroup.closure (Set.range fun i => F.blockPerm (u i)) = F.blockPerm.range ∧
      ∀ i, F.displacement (u i) + (fun x => a (F.blockPerm (u i) x)) + a ∈ F.normalSpace F.blockKernel le_rfl := by
  obtain ⟨hKrank,_,hD⟩ := F.regular_top_rank_six_profile hU hrank hsq
  obtain ⟨u,hu,hgen⟩ := F.exists_regular_eight_standard_lifts e c hc he
  let K := F.blockKernel
  let D := relativeBurnsideDenominator K
  let : D.Normal := inferInstanceAs (Subgroup.normalClosure (relativeBurnsideDefects K)).Normal
  let L := elementaryEightLabelMap e
  let B := (F.normalSpace K le_rfl).map L.toLinearMap
  have hDK : D ≤ K := relativeBurnsideDenominator_le K
  have hAug : (F.normalSpace D hDK).map L.toLinearMap = augmentation B := by
    rw [F.normalSpace_relativeDenominator_eq_augmentation K le_rfl]
    exact elementaryEightLabelMap_augmentation e c hc he _
  have hcard (M : Subgroup U) (hM : M ≤ K) : Nat.card ((F.normalSpace M hM).map L.toLinearMap) = Nat.card M :=
    (Nat.card_congr (L.submoduleMap (F.normalSpace M hM)).toEquiv).symm.trans (F.card_normalSpace_eq M hM)
  have hDindex : D.relIndex K = 8 := by
    rw [relativeBurnside_relIndex_eq_pow_normalGen hU K,hKrank]
    decide
  have hhead : Nat.card B = 8 * Nat.card (augmentation B) := by
    rw [hcard K le_rfl,← hAug,hcard D hDK]
    have h := D.relIndex_mul_card (K := K)
    rw [hDindex,inf_eq_left.mpr hDK] at h
    exact h.symm
  have hSquare (i : Fin 3) : (u i)^2 ∈ D := by
    change (u i)^2 ∈ relativeBurnsideDenominator F.blockKernel
    rw [hD]
    refine ⟨Subgroup.subset_normalClosure (Or.inr ⟨⟨u i,Subgroup.mem_top _⟩,rfl⟩),?_⟩
    change F.blockPerm ((u i)^2) = 1
    rw [map_pow,hsq]
  have hMixed (i j : Fin 3) : ⁅u i,u j⁆ ∈ D := by
    change ⁅u i,u j⁆ ∈ relativeBurnsideDenominator F.blockKernel
    rw [hD]
    refine ⟨Subgroup.subset_normalClosure (Or.inl ⟨⟨u i,⟨u j,Subgroup.mem_top _⟩⟩,rfl⟩),?_⟩
    change F.blockPerm ⁅u i,u j⁆ = 1
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,← map_mul,← map_mul]
    let f := F.blockPerm.rangeRestrict
    have hcomm : f (u i * u j) = f (u j * u i) :=
      (injective_xor_actor e.injective he) (by rw [map_mul,map_mul,xor_actor_mul he,xor_actor_mul he,BitVec.xor_comm])
    exact congrArg Subtype.val hcomm
  obtain ⟨a,ha⟩ := F.exists_source_orientation_of_regular_eight_carries e c he u
    (fun i => hu i ▸ regularEightDirection_ne_zero i)
    (fun i j hij => regularEightDirection_injective ((hu i).symm.trans (hij.trans (hu j))))
    (row27_mem_iff_inJ2 B hrow) D hDK
    (fun z hz => (row27_augmentation B hrow hhead z).mp (hAug ▸ hz))
    hSquare (fun i j _ => hMixed i j)
  exact ⟨u,a,hu,hgen,ha⟩

/-- info: 'Erdos1162.CyclicBlockCoordinates.exists_source_orientation_of_regular_rank_six_row27' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_source_orientation_of_regular_rank_six_row27

end Erdos1162.CyclicBlockCoordinates
