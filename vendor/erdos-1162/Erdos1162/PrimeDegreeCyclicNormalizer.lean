module

public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.NormNum

/-!
# Normalizers of prime-order subgroups in prime degree

In a finite group acting faithfully on `p` points, a subgroup of prime order `p` is its own
centralizer (`centralizer_eq_self_of_card_eq_prime`) and has normalizer of order at most `p(p - 1)`
(`card_normalizer_le_of_card_eq_prime`).
-/

public section

set_option autoImplicit false

open Equiv

namespace Erdos1162

/-- A permutation of prime order `p` on `p` points is a full cycle, so its centralizer has
order `p`. -/
private theorem card_centralizer_of_orderOf_eq_prime {p : ℕ} (hp : p.Prime) (σ : Perm (Fin p))
    (hσ : orderOf σ = p) : Nat.card (Subgroup.centralizer ({σ} : Set (Perm (Fin p)))) = p := by
  have hcard : Fintype.card (Fin p) = p := Fintype.card_fin p
  have hcyc : σ.IsCycle :=
    Perm.isCycle_of_prime_order'' (by rw [hcard]; exact hp) (hσ.trans hcard.symm)
  have hsupp : σ.support.card = p := hcyc.orderOf.symm.trans hσ
  rw [Perm.nat_card_centralizer, hcyc.cycleType, hsupp, hcard]
  simp

/-- In a group acting faithfully on `p` points, a subgroup of prime order `p` is its own
centralizer. -/
theorem centralizer_eq_self_of_card_eq_prime {p : ℕ} (hp : p.Prime) {G : Type*}
    [Group G] [Finite G] [MulAction G (Fin p)] [FaithfulSMul G (Fin p)]
    (C : Subgroup G) (hC : Nat.card C = p) : Subgroup.centralizer (C : Set G) = C := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := C) p (hC ▸ dvd_rfl)
  have hgG : orderOf (g : G) = p := (Subgroup.orderOf_coe g).trans hg
  have hzp : Subgroup.zpowers (g : G) = C :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr g.2)
      (by rw [Nat.card_zpowers, hgG, hC])
  let φ := MulAction.toPermHom G (Fin p)
  have hφ : Function.Injective φ := MulAction.toPerm_injective
  have hφg : orderOf (φ g) = p := (orderOf_injective φ hφ g).trans hgG
  have hmap : (Subgroup.centralizer (C : Set G)).map φ ≤ Subgroup.centralizer {φ g} := by
    rintro _ ⟨x, hx, rfl⟩
    refine Subgroup.mem_centralizer_iff.mpr ?_
    rintro _ rfl
    rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_iff.mp hx g g.2]
  have hsmall : Nat.card (Subgroup.centralizer (C : Set G)) ≤ p :=
    calc Nat.card (Subgroup.centralizer (C : Set G))
        = Nat.card ((Subgroup.centralizer (C : Set G)).map φ) :=
          (Subgroup.card_map_of_injective hφ).symm
      _ ≤ Nat.card (Subgroup.centralizer {φ g}) := Subgroup.card_le_of_le hmap
      _ = p := card_centralizer_of_orderOf_eq_prime hp _ hφg
  have hself : C ≤ Subgroup.centralizer (C : Set G) := by
    intro x hx
    refine Subgroup.mem_centralizer_iff.mpr fun y hy => ?_
    rw [← hzp] at hx hy
    obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact (Commute.zpow_zpow_self (g : G) b a).eq
  exact (Subgroup.eq_of_le_of_card_ge hself (hsmall.trans hC.ge)).symm

/-- In a group acting faithfully on `p` points, a subgroup of prime order `p` has normalizer
of order at most `p (p - 1)`. -/
theorem card_normalizer_le_of_card_eq_prime {p : ℕ} (hp : p.Prime) {G : Type*}
    [Group G] [Finite G] [MulAction G (Fin p)] [FaithfulSMul G (Fin p)]
    (C : Subgroup G) (hC : Nat.card C = p) :
    Nat.card (Subgroup.normalizer (C : Set G)) ≤ p * (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic C := isCyclic_of_prime_card hC
  have hauto : Nat.card (MulAut C) = p - 1 := by
    rw [IsCyclic.card_mulAut, hC, Nat.totient_prime hp]
  have : Finite (MulAut C) := Nat.finite_of_card_ne_zero (by rw [hauto]; have := hp.two_le; omega)
  let ψ := C.normalizerMonoidHom
  have hker : Nat.card ψ.ker ≤ p := by
    have hmem (x : ψ.ker) : ((x : Subgroup.normalizer (C : Set G)) : G) ∈
        Subgroup.centralizer (C : Set G) := by
      have h : (x : Subgroup.normalizer (C : Set G)) ∈
          (Subgroup.centralizer (C : Set G)).subgroupOf (Subgroup.normalizer (C : Set G)) := by
        rw [← Subgroup.normalizerMonoidHom_ker]
        exact x.2
      exact Subgroup.mem_subgroupOf.mp h
    have hembed : Function.Injective
        (fun x : ψ.ker => (⟨_, hmem x⟩ : Subgroup.centralizer (C : Set G))) :=
      fun x y hxy => Subtype.ext (Subtype.ext (Subtype.mk.inj hxy))
    calc Nat.card ψ.ker ≤ Nat.card (Subgroup.centralizer (C : Set G)) :=
          Nat.card_le_card_of_injective _ hembed
      _ = p := by rw [centralizer_eq_self_of_card_eq_prime hp C hC, hC]
  have hrange : Nat.card ψ.range ≤ p - 1 := hauto ▸ Subgroup.card_le_card_group _
  have hsplit := ψ.ker.card_mul_index
  rw [Subgroup.index_ker] at hsplit
  rw [← hsplit]
  exact Nat.mul_le_mul hker hrange

end Erdos1162
