module

public import Erdos1162.QuotientMapComparison
public import Erdos1162.NaturalFourQuotientCount
public import Erdos1162.NaturalFourDerivedKernel
public import Erdos1162.NineAffineProjectiveQuotient

/-!
# Quotient map comparison for primitive affine nine-point groups

`primitive_nine_affine_solvable` shows that a primitive `U ≤ S₉` with a nontrivial commutative
minimal normal subgroup is solvable, through its ternary translation, binary central and four-point
projective layers. `primitive_nine_affine_quotient_maps_le` compares all proper quotient axes with a
six-label group: for some `V ≤ S₆` and constant `D`, the quotient maps from any `J ≤ S_b` to `U`
number at most the epimorphisms `J → U` plus `D` times the quotient maps to `V`.
-/

public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

private theorem symmetric_four_solvable : Group.IsSolvable (Perm (Fin 4)) := by
  have he := (MulEquiv.subgroupCongr quartetPairingOnFour_ker).trans kleinBlockBinaryEquiv
  have hc : IsMulCommutative quartetPairingOnFour.ker := IsMulCommutative.of_comm (fun x y =>
    he.injective (by rw [map_mul,map_mul,mul_comm]))
  refine ⟨⟨3,?_⟩⟩
  rw [derivedSeries_succ,symmetric_four_secondDerived_eq_pairing_ker]
  exact Subgroup.commutator_self_eq_bot_iff.mpr hc

/-- The actual primitive affine group is solvable by its ternary
translation, binary central, and four-point projective layers. -/
theorem primitive_nine_affine_solvable
    (U : Subgroup (Perm (Fin 9))) (hU : IsPreprimitive U (Fin 9))
    (N : Subgroup U) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ N → K = ⊥ ∨ K = N) :
    Group.IsSolvable U := by
  obtain ⟨P,π,_,hcent,_⟩ := primitive_nine_affine_projective_quotient U hU N hne hmin
  let : Group.IsSolvable (Perm (Fin 4)) := symmetric_four_solvable
  let : IsMulCommutative π.ker := IsMulCommutative.of_comm (fun x y =>
    Subtype.ext (Subgroup.mem_center_iff.mp (hcent y.property) x.val))
  let : Group.IsSolvable (U ⧸ N) := Group.isSolvable_of_ker_le_range π.ker.subtype π (by simp)
  exact Group.isSolvable_of_subgroup_quotient N

private theorem binary_times_projective_has_six_label_action (P : Subgroup (Perm (Fin 4))) :
    ∃ f : P × Multiplicative (ZMod 2) →* Perm (Fin 6), Function.Injective f := by
  let C := Multiplicative (ZMod 2)
  have hC : Nat.card C = 2 := (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2)
  have hn : Nat.card (Fin 4 ⊕ C) = 6 := by rw [Nat.card_sum,Nat.card_fin,hC]
  let e := Finite.equivFinOfCardEq hn
  let g := (Perm.sumCongrHom (Fin 4) C).comp (P.subtype.prodMap (toPermHom C C))
  exact ⟨e.permCongrHom.toMonoidHom.comp g,e.permCongrHom.injective.comp
    (Perm.sumCongrHom_injective.comp (P.subtype_injective.prodMap toPerm_injective))⟩

/-- All proper quotient axes of a primitive affine action on nine labels
compare to a literal six-label permutation group. The only extra term is
the number of epimorphisms onto the original action. -/
theorem primitive_nine_affine_quotient_maps_le
    (U : Subgroup (Perm (Fin 9))) (hU : IsPreprimitive U (Fin 9))
    (N : Subgroup U) [N.Normal] [IsMulCommutative N] (hne : N ≠ ⊥)
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ N → K = ⊥ ∨ K = N) :
    ∃ (V : Subgroup (Perm (Fin 6))) (D : ℕ), ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J U) ≤
        Nat.card {f : J →* U // Function.Surjective f} + D*Nat.card (OrbitQuotientMap J V) := by
  obtain ⟨P,π,hπ,hcent,hK⟩ := primitive_nine_affine_projective_quotient U hU N hne hmin
  obtain ⟨f,hf⟩ := binary_times_projective_has_six_label_action P
  let Q := U ⧸ N
  let D := Nat.card {M : Subgroup Q // M.Normal}*(1+2^Nat.card P)
  refine ⟨f.range,D,fun b J => ?_⟩
  let q := QuotientGroup.mk' N
  have hproper (M : Subgroup U) (hM : M.Normal) (hMbot : M ≠ ⊥) : q.ker ≤ M := by
    let := hM
    rw [QuotientGroup.ker_mk' N]
    exact primitive_commutative_minimal_normal_le_nontrivial_normal hU (0 : Fin 9) N hne hmin M hMbot
  have hsplit := card_orbitQuotientMap_le_of_ker_le J q
    (QuotientGroup.mk'_surjective N) hproper
  have hproj := card_orbitQuotientMap_le_of_ker_le_center hπ hcent hK J
  rw [orbit_quotient_maps_congr J (MonoidHom.ofInjective hf)] at hproj
  exact hsplit.trans ((Nat.add_le_add_right hproj _).trans_eq (Nat.add_comm ..))

/-- info: 'Erdos1162.primitive_nine_affine_quotient_maps_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primitive_nine_affine_quotient_maps_le

/-- info: 'Erdos1162.primitive_nine_affine_solvable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primitive_nine_affine_solvable

end Erdos1162
