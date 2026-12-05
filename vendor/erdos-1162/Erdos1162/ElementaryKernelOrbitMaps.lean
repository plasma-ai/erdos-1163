module

public import Erdos1162.DualKernelSeparation
public import Erdos1162.OrbitKernelComparison
import Erdos1162.SmallOrbitDeletion
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Orbit quotient maps through an elementary kernel

A finite elementary abelian `p`-group has at most its order in characters to `ℤ/p`. Suppose
`π : U → Q` is onto with elementary abelian `p`-kernel and, for each invariant kernel subgroup,
there are `t` characters whose `U`-conjugates cut out that subgroup. Then every `J ≤ S_b` satisfies
`|OrbitQuotientMap J U| ≤ |ker π|^(t + rank Q) p^((b+1)t) |OrbitQuotientMap J Q|`
(`elementary_kernel_quotient_maps_le`).
-/

public section

set_option autoImplicit false

open Equiv

namespace Erdos1162

/-- The prime characters of an elementary kernel are its linear dual. -/
private theorem elementary_character_card_le {K V : Type} [Group K] [Finite K]
    [AddCommGroup V] (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (e : K ≃* Multiplicative V) :
    Nat.card (K →* Multiplicative (ZMod p)) ≤ Nat.card K := by
  let : Finite V := Finite.of_injective (fun v => e.symm (Multiplicative.ofAdd v))
    (e.symm.injective.comp Multiplicative.ofAdd.injective)
  let : Finite (Module.Dual (ZMod p) V) := Finite.of_injective
    (fun f : Module.Dual (ZMod p) V => (f : V → ZMod p)) DFunLike.coe_injective
  let asAdd (χ : K →* Multiplicative (ZMod p)) : V →+ ZMod p :=
    { toFun := fun v => (χ (e.symm (Multiplicative.ofAdd v))).toAdd
      map_zero' := by simp
      map_add' := fun x y => by
        change (χ (e.symm (Multiplicative.ofAdd x * Multiplicative.ofAdd y))).toAdd = _
        rw [map_mul,map_mul]
        rfl }
  let f (χ : K →* Multiplicative (ZMod p)) : Module.Dual (ZMod p) V :=
    (asAdd χ).toZModLinearMap p
  have hf : Function.Injective f := by
    intro χ ψ h
    apply MonoidHom.ext
    intro k
    have he := LinearMap.congr_fun h (e k).toAdd
    change (χ (e.symm (Multiplicative.ofAdd (e k).toAdd))).toAdd =
      (ψ (e.symm (Multiplicative.ofAdd (e k).toAdd))).toAdd at he
    apply Multiplicative.toAdd.injective
    simpa only [ofAdd_toAdd,e.symm_apply_apply] using he
  apply (Nat.card_le_card_of_injective f hf).trans_eq
  rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd,
    Module.natCard_eq_pow_finrank (K := ZMod p) (V := Module.Dual (ZMod p) V),
    Module.natCard_eq_pow_finrank (K := ZMod p) (V := V), Subspace.dual_finrank_eq]

/-- A separating tuple controls the number of lifts through an elementary
kernel. The exterior action is unrestricted. -/
theorem elementary_kernel_quotient_maps_le {b t : ℕ} {U Q V : Type}
    [Group U] [Finite U] [Group Q] [Finite Q] [AddCommGroup V]
    (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (π : U →* Q) (hπ : Function.Surjective π) (e : π.ker ≃* Multiplicative V)
    (hsep : OrbitFibre.SeparatesKernelQuotients π (Multiplicative (ZMod p)) t)
    (J : Subgroup (Perm (Fin b))) :
    Nat.card (OrbitQuotientMap J U) ≤
      Nat.card π.ker^(t+Group.rank Q) * p^((b+1)*t) * Nat.card (OrbitQuotientMap J Q) := by
  classical
  let : IsMulCommutative π.ker := isMulCommutative_iff.mpr fun x y =>
    e.injective (by simp only [map_mul,mul_comm])
  let : Fintype (OrbitFibre J Q) := Fintype.ofFinite _
  rw [card_orbitQuotientMap_eq_fibre,card_orbitQuotientMap_eq_fibre]
  let f := OrbitFibre.quotientImage (J := J) π hπ
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  have hi : Nat.card (OrbitFibre.InvariantKernelSubgroups π) ≤ Nat.card π.ker^t :=
    (OrbitFibre.card_invariants_le_characters π t hsep).trans
      (Nat.pow_le_pow_left (elementary_character_card_le p e) t)
  have hp : p.Prime := Fact.out
  have hcard : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd,Nat.card_eq_fintype_card,ZMod.card]
  have each (T : OrbitFibre J Q) : Nat.card {S : OrbitFibre J U // f S = T} ≤
      Nat.card π.ker^(t+Group.rank Q) * p^((b+1)*t) := by
    have hh : Nat.card (T.exteriorKernel →* Multiplicative (ZMod p)) ≤ p^(b+1) := by
      simpa [hcard,hp.primeFactors,Nat.add_comm] using
        card_permutation_subgroup_hom_le T.exteriorKernel (Multiplicative (ZMod p))
    apply (OrbitFibre.card_quotientImage_fibre_le_range π hπ T).trans
    apply ((Nat.mul_le_mul_right _ (OrbitFibre.card_restrictions_le_characters π hπ T t hsep))).trans
    rw [pow_add,pow_mul,mul_right_comm (Nat.card π.ker^t)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hi (Nat.pow_le_pow_left hh t))
  exact (Finset.sum_le_sum (fun T _ => each T)).trans_eq
    (by simp [← Nat.card_eq_fintype_card,mul_comm])

end Erdos1162

/-- info: 'Erdos1162.elementary_kernel_quotient_maps_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.elementary_kernel_quotient_maps_le
