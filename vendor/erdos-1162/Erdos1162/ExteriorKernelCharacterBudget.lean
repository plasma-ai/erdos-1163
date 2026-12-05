module

public import Erdos1162.OrbitKernelComparison
public import Erdos1162.OrbitKernelCharacters

/-!
# Character budget over exterior kernels

For an orbit fibre over `Q`, `exteriorKernel_index_le` bounds the exterior kernel's index in `J` by
`|Q|`. Suppose `π : U → Q` is surjective with commutative kernel, and each invariant subgroup of
`ker π` is cut out by the conjugates of `t` characters to `C`. If `M` bounds the character count on
each exterior kernel, `quotient_maps_le_of_exterior_character_bound` bounds the orbit quotient map
count to `U` by the count to `Q` times `|ker π|^{rank Q}·M^t` and the number of invariant kernel
subgroups.
-/

public section

set_option autoImplicit false

open Equiv

namespace Erdos1162

/-- An exterior kernel sits in the literal exterior and has index at most
the order of its paired local group. -/
theorem exteriorKernel_index_le {G Q : Type} [Group G] [Group Q] [Finite Q]
    {J : Subgroup G} (T : OrbitFibre J Q) :
    T.exteriorKernel ≤ J ∧ T.exteriorKernel.relIndex J ≤ Nat.card Q := by
  obtain ⟨⟨N,f⟩,rfl⟩ := (orbitQuotientMapEquivFibre J).surjective T
  let := N.property
  let T := quotientFibre N.val f.val f.property
  change T.exteriorKernel ≤ J ∧ (T.exteriorKernel.subgroupOf J).index ≤ Nat.card Q
  refine ⟨fun x hx => ?_,?_⟩
  · change (x,1) ∈ T.val at hx
    exact hx.choose
  have he : T.exteriorKernel.subgroupOf J = f.val.ker := by
    ext x
    change (x.val,1) ∈ T.val ↔ f.val x = 1
    rw [mem_quotientFibre,map_one]
  rw [he,Subgroup.index_ker]
  exact f.val.range.card_le_card_group.trans
    (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective N.val))

/-- A uniform exterior character cap over the literal kernel fibres controls
the total quotient count. -/
theorem quotient_maps_le_of_exterior_character_bound {G U Q C : Type}
    [Group G] [Finite G] [Group U] [Finite U] [Group Q] [Finite Q]
    [Group C] [Finite C] (π : U →* Q) (hπ : Function.Surjective π) [IsMulCommutative π.ker]
    (J : Subgroup G) {t M : ℕ} (hsep : OrbitFibre.SeparatesKernelQuotients π C t)
    (hchar : ∀ T : OrbitFibre J Q, Nat.card (T.exteriorKernel →* C) ≤ M) :
    Nat.card (OrbitQuotientMap J U) ≤
      Nat.card (OrbitFibre.InvariantKernelSubgroups π) * Nat.card π.ker ^ Group.rank Q * M^t *
        Nat.card (OrbitQuotientMap J Q) := by
  classical
  let : Fintype (OrbitFibre J Q) := Fintype.ofFinite _
  rw [card_orbitQuotientMap_eq_fibre,card_orbitQuotientMap_eq_fibre]
  let f := OrbitFibre.quotientImage (J := J) π hπ
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  have each (T : OrbitFibre J Q) : Nat.card {S : OrbitFibre J U // f S = T} ≤
      Nat.card (OrbitFibre.InvariantKernelSubgroups π) * M^t * Nat.card π.ker ^ Group.rank Q := by
    apply (OrbitFibre.card_quotientImage_fibre_le_range π hπ T).trans
    apply Nat.mul_le_mul_right
    apply (OrbitFibre.card_restrictions_le_characters π hπ T t hsep).trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hchar T) t)
  apply (Finset.sum_le_sum (fun T _ => each T)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
  simp only [Nat.cast_id, mul_comm, mul_left_comm]

end Erdos1162
