module

public import Erdos1162.QuotientMapComparison
public import Erdos1162.OrbitQuotientCover

/-!
# Quotient-map comparator for a kernel of order two

If a finite group `R` maps onto `P ≤ S_v` with kernel of order at most two,
`exists_binary_kernel_orbit_quotient_comparator` gives `Q ≤ S_{v+2}` and a constant `C` with
`|OrbitQuotientMap J R| ≤ C |OrbitQuotientMap J Q|` for every `J ≤ S_b`. The kernel is central, and
the comparison uses the faithful product action of `P × C₂` on `v + 2` labels.
-/

public section

set_option autoImplicit false

noncomputable section

open Equiv

namespace Erdos1162

private abbrev C2 := Multiplicative (ZMod 2)

private def pairActionEquiv : C2 ≃ Fin 2 :=
  Multiplicative.toAdd.trans (ZMod.finEquiv 2).symm.toEquiv

private def pairAction : C2 →* Perm (Fin 2) :=
  pairActionEquiv.permCongrHom.toMonoidHom.comp (MulAction.toPermHom C2 C2)

private def productAction {v : ℕ} (P : Subgroup (Perm (Fin v))) :
    P × C2 →* Perm (Fin (v+2)) :=
  (finSumFinEquiv (m := v) (n := 2)).permCongrHom.toMonoidHom.comp
    ((Perm.sumCongrHom (Fin v) (Fin 2)).comp
      ((P.subtype.comp (MonoidHom.fst _ _)).prod (pairAction.comp (MonoidHom.snd _ _))))

private theorem productAction_injective {v : ℕ} (P : Subgroup (Perm (Fin v))) :
    Function.Injective (productAction P) := by
  intro x y h
  have he := Perm.sumCongrHom_injective
    ((finSumFinEquiv (m := v) (n := 2)).permCongrHom.injective h)
  apply Prod.ext
  · exact Subtype.val_injective (congrArg (fun z : Perm (Fin v) × Perm (Fin 2) => z.1) he)
  · exact MulAction.toPerm_injective
      (pairActionEquiv.permCongrHom.injective (congrArg Prod.snd he))

private theorem small_normal_subgroup_central {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (hK : Nat.card K ≤ 2) :
    ∀ z ∈ K, ∀ x : G, z*x = x*z := by
  by_cases hs : Nat.card K ≤ 1
  · have hbot := K.card_le_one_iff_eq_bot.mp hs
    intro z hz x
    have he : z = 1 := Subgroup.mem_bot.mp (hbot ▸ hz)
    simp [he]
  have hcard : Nat.card K = 2 := le_antisymm hK (Nat.succ_le_of_lt (Nat.lt_of_not_ge hs))
  obtain ⟨a,_,hunique⟩ := (Nat.card_eq_two_iff' (1 : K)).mp hcard
  intro z hz x
  by_cases h : z = 1
  · simp [h]
  let k : K := ⟨z,hz⟩
  let c := MulAut.conjNormal (H := K) x
  have hk : k ≠ 1 := fun he => h (congrArg Subtype.val he)
  have hc : c k ≠ 1 := fun he => hk (c.injective (he.trans (map_one c).symm))
  have he := congrArg Subtype.val ((hunique (c k) hc).trans (hunique k hk).symm)
  change x*z*x⁻¹ = z at he
  simpa only [mul_assoc,inv_mul_cancel,mul_one] using (congrArg (·*x) he).symm

/-- A quotient on `v` labels with kernel of order at most two admits a uniform
quotient-map comparison on `v + 2` labels. -/
theorem exists_binary_kernel_orbit_quotient_comparator {v : ℕ} {R : Type*} [Group R] [Finite R]
    (P : Subgroup (Perm (Fin v))) (π : R →* P) (hπ : Function.Surjective π)
    (hK : Nat.card π.ker ≤ 2) :
    ∃ Q : Subgroup (Perm (Fin (v+2))), ∃ C : ℕ, ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
      Nat.card (OrbitQuotientMap J R) ≤ C * Nat.card (OrbitQuotientMap J Q) := by
  let Q := (productAction P).range
  let e := (MonoidHom.ofInjective (productAction_injective P)).symm
  let C := Nat.card {N : Subgroup R // N.Normal} * (1+2^Nat.card P)
  refine ⟨Q,C,fun b J => ?_⟩
  apply (card_orbitQuotientMap_le_of_ker_le_center hπ (fun z hz => Subgroup.mem_center_iff.mpr
    fun r => (small_normal_subgroup_central π.ker hK z hz r).symm) hK J).trans
  exact Nat.mul_le_mul_left C (orbitQuotientMap_card_le_of_surjective J e.toMonoidHom e.surjective)

end Erdos1162

/-- info: 'Erdos1162.exists_binary_kernel_orbit_quotient_comparator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.exists_binary_kernel_orbit_quotient_comparator
