module

public import Erdos1162.ConfigurationCoordinates
public import Erdos1162.CanonicalSubgroups
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Index

/-!
# Orders of subgroups realized from configurations

For a fixed profile, `configurationQuotientSubgroup` sends each binary subspace `U` to a subgroup in
block quotient coordinates. The assignment is injective, its value has order `2^(dim U)`, and full
projection onto a block is equivalent to full linear projection of `U` there.
`card_configurationBlockLift` gives the order of the realized subgroup by multiplying `2^(dim U)` by
two for each dihedral or extraspecial orbit and by three for each marked orbit.
-/

@[expose] public section

namespace Erdos1162

/-- The binary subspace expressed in the quotient coordinates of the actual orbit blocks. -/
noncomputable def configurationQuotientSubgroup {R : ℕ} {ε : Bool} (p : ↥(profileFiber R ε))
    (U : Submodule (ZMod 2) (Fin R → ZMod 2)) :
    Subgroup (∀ i : ProfileBlock ε p.val, Multiplicative (Fin (profileOrbitRank i.1) → ZMod 2)) :=
  U.toAddSubgroup.toSubgroup.map (configurationQuotientEquiv p).toMonoidHom

theorem configurationQuotientSubgroup_injective {R : ℕ} {ε : Bool} (p : ↥(profileFiber R ε)) :
    Function.Injective (configurationQuotientSubgroup p) :=
  (Subgroup.map_injective (f := (configurationQuotientEquiv p).toMonoidHom)
    (configurationQuotientEquiv p).injective).comp
    (AddSubgroup.toSubgroup.injective.comp Submodule.toAddSubgroup_injective)

/-- Surjectivity on a block in the product group is equivalent to full linear projection. -/
theorem configurationQuotientSubgroup_full_iff {R : ℕ} {ε : Bool} (p : ↥(profileFiber R ε))
    (U : Submodule (ZMod 2) (Fin R → ZMod 2)) (i : ProfileBlock ε p.val) :
    Function.Surjective (fun u : configurationQuotientSubgroup p U => u.val i) ↔
      U.map (configurationProjection p i) = ⊤ := by
  rw [Submodule.eq_top_iff']
  constructor
  · intro h v
    obtain ⟨⟨_, x, hx, rfl⟩, he⟩ := h (Multiplicative.ofAdd v)
    exact ⟨x.toAdd, hx, he⟩
  · intro h v
    obtain ⟨x, hx, he⟩ := h v.toAdd
    exact ⟨⟨configurationQuotientEquiv p (Multiplicative.ofAdd x),
      Multiplicative.ofAdd x, hx, rfl⟩, he⟩

/-- Counting in block coordinates preserves the dimension and hence the order of the subspace. -/
theorem card_configurationQuotientSubgroup {R : ℕ} {ε : Bool} (p : ↥(profileFiber R ε))
    (U : Submodule (ZMod 2) (Fin R → ZMod 2)) :
    Nat.card (configurationQuotientSubgroup p U) = 2 ^ Module.finrank (ZMod 2) U := by
  rw [configurationQuotientSubgroup, Subgroup.card_map_of_injective (configurationQuotientEquiv p).injective]
  change Nat.card U = _
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card]

private theorem card_ker_piMap {ι : Type*} [Fintype ι] {G B : ι → Type*}
    [∀ i, Group (G i)] [∀ i, Group (B i)] (q : (i : ι) → G i →* B i) :
    Nat.card (blockMap q).ker = ∏ i, Nat.card (q i).ker := by
  let e : (blockMap q).ker ≃ (∀ i, (q i).ker) :=
    { toFun := fun x i => ⟨x.val i, congrFun (show blockMap q x.val = 1 from x.property) i⟩
      invFun := fun y => ⟨fun i => (y i).val, funext fun i => (y i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_pi]

variable (M : (i : Fin 6) → BinaryOrbitBlock (profileOrbitDegree i) (profileOrbitRank i)
  (profileOrbitKernelCard i) (profileOrbitNormalizer i))

/-- The product kernel contributes one factor of two per dihedral and extraspecial
orbit and one factor of three per marked orbit. -/
theorem card_configurationKernel {ε : Bool} (p : OrbitProfile) :
    Nat.card (blockMap (fun i : ProfileBlock ε p => (M i.1).quotient)).ker =
      2 ^ (p.1.1.1.1 + p.1.2) * 3 ^ p.2.toNat := by
  rw [card_ker_piMap]
  simp_rw [BinaryOrbitBlock.card_ker]
  rw [Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp [profileMultiplicity, profileOrbitKernelCard, Fin.prod_univ_succ, pow_add, mul_assoc]

/-- The order of the subgroup on the labelled point set, including the kernel
orders of the nonabelian blocks. -/
theorem card_configurationBlockLift {R : ℕ} {ε : Bool} {Ω : Type*} (p : ↥(profileFiber R ε))
    (label : (Σ i : ProfileBlock ε p.val, Fin (profileOrbitDegree i.1)) ≃ Ω)
    (U : Submodule (ZMod 2) (Fin R → ZMod 2)) :
    Nat.card (realizeBlockLift (fun i : ProfileBlock ε p.val => (M i.1).group) label
      (fun i => (M i.1).quotient) (configurationQuotientSubgroup p U)) =
      2 ^ (Module.finrank (ZMod 2) U + p.val.1.1.1.1 + p.val.1.2) * 3 ^ p.val.2.toNat := by
  let q := blockMap (fun i : ProfileBlock ε p.val => (M i.1).quotient)
  let H := configurationQuotientSubgroup p U
  have hsur : Function.Surjective q := Function.Surjective.piMap fun i => (M i.1).quotient_surjective
  have h := Subgroup.relIndex_mul_relIndex ⊥ q.ker (H.comap q) bot_le (Subgroup.ker_le_comap q H)
  rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, Subgroup.relIndex_ker,
    Subgroup.map_comap_eq_self_of_surjective hsur] at h
  rw [card_realizeBlockLift]
  change Nat.card (H.comap q) = _
  rw [← h, card_configurationKernel M p.val, card_configurationQuotientSubgroup]
  simp only [pow_add]
  ac_rfl

end Erdos1162
