module

public import Erdos1162.BinaryQuadraticLifts
public import Erdos1162.FullMixedSubspaces
import all Erdos1162.BinaryQuadraticLifts

/-!
# Subgroups with full mixed cyclic-four quotients

`FullMixedCyclicFourSubgroup` consists of subgroups whose binary image surjects onto each
cyclic-four parity coordinate and each quadratic block. Suppose the quotient kernel has the
specified elementary abelian coordinates and the square of each group element has the prescribed
parity and quadratic values in those coordinates. Then `card_fullMixedCyclicFourSubgroup_le` bounds
the count by the sum of `2^{dim U·dim L}` over incident full pairs of relation spaces `L` and binary
images `U`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators Classical

namespace Erdos1162

attribute [local instance] Fintype.ofFinite

variable {G : Type} [Group G] {d a : ℕ} {W ι : Type} [Fintype ι]
  [AddCommGroup W] [Module (ZMod 2) W]
  {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod 2) (V i)]

local notation "K" => ZMod 2
local notation "A" => (Fin a → K)

/-- The actual subgroups whose binary quotient maps onto each light
coordinate and each heavy coordinate. -/
abbrev FullMixedCyclicFourSubgroup (f : G →* Multiplicative (Fin d → K))
    (e : (Fin d → K) ≃ₗ[K] ((W × A) × ∀ i, V i)) :=
  {H : Subgroup G //
    (∀ i, Function.Surjective (fun h : H => (e (f h.val).toAdd).1.2 i)) ∧
    (∀ i, Function.Surjective (fun h : H => (e (f h.val).toAdd).2 i))}

private def mixedCyclicFourRelationCoordinates :
    (Fin a ⊕ ι → K) ≃ₗ[K] (A × (ι → K)) :=
  LinearEquiv.sumPiEquivProdPi K (Fin a) ι (fun _ => K)

private theorem mixedCyclicFourRelations_incident
    (f : G →* Multiplicative (Fin d → K))
    (κ : Multiplicative (Fin a ⊕ ι → K) ≃* f.ker)
    (e : (Fin d → K) ≃ₗ[K] ((W × A) × ∀ i, V i))
    (q : ∀ i, QuadraticForm K (V i))
    (hsq : ∀ g : G, binaryQuadraticSquareCoordinate f κ g =
      Sum.elim (fun i => (e (f g).toAdd).1.2 i) (fun i => q i ((e (f g).toAdd).2 i)))
    {H : Subgroup G} {U : Submodule K (Fin d → K)}
    (hU : H.map f = U.toAddSubgroup.toSubgroup)
    (b : (binaryQuadraticRelations (binaryQuadraticKernelSubspace f κ H)).map
      mixedCyclicFourRelationCoordinates.toLinearMap) (u : U) :
    (∑ i, b.val.1 i * (e u.val).1.2 i) + (∑ i, b.val.2 i * q i ((e u.val).2 i)) = 0 := by
  have hu : Multiplicative.ofAdd u.val ∈ H.map f := by
    rw [hU]
    exact u.property
  obtain ⟨g,hg,hge⟩ := Subgroup.mem_map.mp hu
  have hs : binaryQuadraticSquareCoordinate f κ g ∈ binaryQuadraticKernelSubspace f κ H := by
    rw [mem_binaryQuadraticKernelSubspace, binaryQuadraticSquareCoordinate_apply_chart]
    exact H.pow_mem hg 2
  obtain ⟨c,hc,hcb⟩ := Submodule.mem_map.mp b.property
  obtain ⟨z,hz,hzc⟩ := Submodule.mem_map.mp hc
  have hz' := (Submodule.mem_dualAnnihilator z).mp hz _ hs
  change dualDotCoordinates z = c at hzc
  rw [apply_eq_sum_dualDotCoordinates, hzc, hsq, hge, Fintype.sum_sum_type] at hz'
  change ((fun i => c (Sum.inl i)),fun i => c (Sum.inr i)) = b.val at hcb
  rw [← hcb]
  exact hz'

/-- The literal quotient images and square relations bound the count of
subgroups by the weighted mixed incidence. -/
theorem card_fullMixedCyclicFourSubgroup_le [Finite G]
    (f : G →* Multiplicative (Fin d → K))
    (κ : Multiplicative (Fin a ⊕ ι → K) ≃* f.ker)
    (e : (Fin d → K) ≃ₗ[K] ((W × A) × ∀ i, V i))
    (q : ∀ i, QuadraticForm K (V i))
    (hsq : ∀ g : G, binaryQuadraticSquareCoordinate f κ g =
      Sum.elim (fun i => (e (f g).toAdd).1.2 i) (fun i => q i ((e (f g).toAdd).2 i))) :
    Nat.card (FullMixedCyclicFourSubgroup f e) ≤
      ∑ L : Submodule K (A × (ι → K)), ∑ U : Submodule K (Fin d → K),
        if IsFullMixedSubspace e q L U then
          2^(Module.finrank K U * Module.finrank K L) else 0 := by
  classical
  let S := FullMixedCyclicFourSubgroup f e
  let P := Submodule K (A × (ι → K))
  let Q := Submodule K (Fin d → K)
  let split : (Fin a ⊕ ι → K) ≃ₗ[K] (A × (ι → K)) :=
    mixedCyclicFourRelationCoordinates
  let relation (H : S) : Submodule K (Fin a ⊕ ι → K) :=
    binaryQuadraticRelations (binaryQuadraticKernelSubspace f κ H.val)
  let L (H : S) : P := (relation H).map split.toLinearMap
  let U (H : S) : Q := AddSubgroup.toZModSubmodule 2 (AddSubgroup.toSubgroup.symm (H.val.map f))
  have hU (H : S) : H.val.map f = (U H).toAddSubgroup.toSubgroup := by
    dsimp only [U]
    rw [AddSubgroup.toZModSubmodule_toAddSubgroup, AddSubgroup.toSubgroup.apply_symm_apply]
  let F (l : P) (u : Q) := {H : S // L H = l ∧ U H = u}
  let encode : S → (Σ l : P, Σ u : Q, F l u) := fun H => ⟨L H,U H,H,rfl,rfl⟩
  have hencode : Function.Injective encode := by
    intro H J h
    exact congrArg (fun x : Σ l : P, Σ u : Q, F l u => x.2.2.val) h
  have hcard : Nat.card S ≤ ∑ l : P, ∑ u : Q, Nat.card (F l u) := by
    simpa only [Nat.card_sigma] using Nat.card_le_card_of_injective encode hencode
  refine hcard.trans (Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun u _ => ?_)
  by_cases h : Nonempty (F l u)
  · obtain ⟨H₀⟩ := h
    have hf (H : F l u) : H.val.val.map f = u.toAddSubgroup.toSubgroup := by
      simpa only [H.property.2] using hU H.val
    let toImage (h : H₀.val.val) : u := ⟨(f h.val).toAdd, by
      have hm : f h.val ∈ H₀.val.val.map f := Subgroup.mem_map.mpr ⟨h.val,h.property,rfl⟩
      rw [hf H₀] at hm
      exact hm⟩
    have hl : ∀ i, Function.Surjective (fun x : u => (e x.val).1.2 i) := by
      intro i y
      obtain ⟨h,hh⟩ := H₀.val.property.1 i y
      exact ⟨toImage h,hh⟩
    have hh : ∀ i, Function.Surjective (fun x : u => (e x.val).2 i) := by
      intro i y
      obtain ⟨h,hh⟩ := H₀.val.property.2 i y
      exact ⟨toImage h,hh⟩
    have hi : ∀ b : l, ∀ x : u,
        (∑ i, b.val.1 i * (e x.val).1.2 i) + (∑ i, b.val.2 i * q i ((e x.val).2 i)) = 0 := by
      rw [← H₀.property.1]
      exact mixedCyclicFourRelations_incident f κ e q hsq (hf H₀)
    rw [ite_eq_left (show IsFullMixedSubspace e q l u from
      ⟨hl,hh,fun r hr v hv => hi ⟨r,hr⟩ ⟨v,hv⟩⟩)]
    have hrel (H : F l u) : relation H.val = relation H₀.val :=
      (Submodule.orderIsoMapComap split).injective (H.property.1.trans H₀.property.1.symm)
    let countMap (H : F l u) : {J : Subgroup G // J.map f = u.toAddSubgroup.toSubgroup ∧
        J ⊓ f.ker = H₀.val.val ⊓ f.ker} :=
      ⟨H.val.val, hf H, inf_ker_eq_of_binaryQuadraticKernelSubspace_eq f κ
        (binaryQuadraticRelations_injective (hrel H))⟩
    have hc := (Nat.card_le_card_of_injective countMap (fun _ _ he =>
      Subtype.ext (Subtype.ext (congrArg (fun v => v.val) he)))).trans
      (card_binaryQuadratic_fixed_image_le f κ u H₀.val.val)
    have hr : Module.finrank K l = Module.finrank K (relation H₀.val) :=
      (congrArg (fun T : P => Module.finrank K T) H₀.property.1.symm).trans
        (split.finrank_map_eq (relation H₀.val))
    rwa [hr]
  · have : IsEmpty (F l u) := ⟨fun x => h ⟨x⟩⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

/-- info: 'Erdos1162.card_fullMixedCyclicFourSubgroup_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_fullMixedCyclicFourSubgroup_le

end Erdos1162
