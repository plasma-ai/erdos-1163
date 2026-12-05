module

public import Erdos1162.DirectPowerDecomposition
public import Mathlib.GroupTheory.IsPerfect
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Minimal normal subgroups.

A normal subgroup `N` of a group `G` satisfies the minimality condition when every normal
subgroup of `G` contained in `N` is trivial or equal to `N`. In a finite group, such a subgroup
that is abelian and nontrivial has prime exponent: some prime `p` dividing its order satisfies
`a ^ p = 1` for all its elements. Such a subgroup that is not abelian is perfect and, in a finite
group, has a direct power decomposition: it is isomorphic to a positive power of a finite simple
centreless group. -/

@[expose] public section

namespace Erdos1162

open Subgroup
open scoped IsMulCommutative

/-- In a finite group, an abelian nontrivial normal subgroup `N` such that every normal subgroup
contained in `N` is trivial or equal to `N` has prime exponent: there is a prime `p` dividing the
order of `N` with `a ^ p = 1` for every `a ∈ N`. -/
theorem exists_prime_forall_pow_eq_one_of_minimal {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥)
    (hmin : ∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N) :
    ∃ p, p.Prime ∧ p ∣ Nat.card N ∧ ∀ a ∈ N, a ^ p = 1 := by
  obtain ⟨p, hp, hpN⟩ := Nat.exists_prime_and_dvd ((one_lt_card_iff_ne_bot N).mpr hN).ne'
  refine ⟨p, hp, hpN, ?_⟩
  -- The elements `a ∈ N` with `a ^ p = 1` form a normal subgroup of `G`.
  let P : Subgroup G :=
    { carrier := {a | a ∈ N ∧ a ^ p = 1}
      mul_mem' := fun {a b} ha hb => by
        have hc : Commute a b := congrArg Subtype.val (mul_comm (⟨a, ha.1⟩ : N) ⟨b, hb.1⟩)
        exact ⟨mul_mem ha.1 hb.1, by rw [hc.mul_pow, ha.2, hb.2, one_mul]⟩
      one_mem' := ⟨one_mem N, one_pow p⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hP : P.Normal := ⟨fun a ha g =>
    ⟨Normal.conj_mem inferInstance a ha.1 g, by rw [conj_pow, ha.2, mul_one, mul_inv_cancel]⟩⟩
  -- By Cauchy's theorem, `P` is nontrivial, so it is all of `N`.
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) p hpN
  have hPbot : P ≠ ⊥ := by
    intro h
    have hxP : (x : G) ∈ P :=
      ⟨x.2, by rw [← SubmonoidClass.coe_pow, ← hx, pow_orderOf_eq_one, OneMemClass.coe_one]⟩
    rw [h, mem_bot, OneMemClass.coe_eq_one] at hxP
    rw [hxP, orderOf_one] at hx
    exact hp.one_lt.ne hx
  have hPN := (hmin P hP fun a ha => ha.1).resolve_left hPbot
  exact fun a ha => (hPN ▸ ha : a ∈ P).2

/-- A nonabelian normal subgroup `E` of a group `G` such that every normal subgroup of `G`
contained in `E` is trivial or equal to `E` is perfect. -/
theorem isPerfect_of_minimal {G : Type*} [Group G] (E : Subgroup G) [E.Normal]
    (hE : ¬IsMulCommutative E) (hmin : ∀ K : Subgroup G, K.Normal → K ≤ E → K = ⊥ ∨ K = E) :
    Group.IsPerfect E := by
  rw [isPerfect_iff]
  refine (hmin ⁅E, E⁆ inferInstance (commutator_le_self E)).resolve_left fun h => hE ?_
  rwa [← le_centralizer_iff_isMulCommutative, ← commutator_eq_bot_iff_le_centralizer]

/-- In a finite group, a nonabelian normal subgroup `E` such that every normal subgroup contained
in `E` is trivial or equal to `E` has a direct power decomposition: it is isomorphic to a positive
power of a finite simple centreless group. -/
theorem nonempty_directPowerDecomposition_of_minimal {G : Type*} [Group G] [Finite G]
    (E : Subgroup G) [E.Normal] (hE : ¬IsMulCommutative E)
    (hmin : ∀ K : Subgroup G, K.Normal → K ≤ E → K = ⊥ ∨ K = E) :
    Nonempty (DirectPowerDecomposition E) := by
  have hperf : Group.IsPerfect E := isPerfect_of_minimal E hE hmin
  have : Nontrivial E := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hE ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩
  -- A maximal proper normal subgroup `M` of `E`; the quotient `E ⧸ M` is simple.
  obtain ⟨M, ⟨hMn, hMtop⟩, hMmax⟩ := (wellFounded_gt (α := Subgroup E)).has_min
    {K | K.Normal ∧ K ≠ ⊤} ⟨⊥, inferInstance, bot_ne_top⟩
  have : Nontrivial (E ⧸ M) := QuotientGroup.nontrivial_iff.mpr hMtop
  have : IsSimpleGroup (E ⧸ M) := by
    refine ⟨fun H _ => ?_⟩
    rw [← map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M) H]
    by_cases htop : H.comap (QuotientGroup.mk' M) = ⊤
    · exact Or.inr (by rw [htop, map_top_of_surjective _ (QuotientGroup.mk'_surjective M)])
    · left
      have hle := QuotientGroup.le_comap_mk' M H
      rw [(hle.lt_or_eq.resolve_left fun hlt => hMmax _ ⟨inferInstance, htop⟩ hlt).symm,
        QuotientGroup.map_mk'_self]
  -- The quotient `E ⧸ M` is perfect and nontrivial, hence nonabelian and centreless.
  have : IsCenterless (E ⧸ M) := by
    rw [isCenterless_iff_not_isMulCommutative, Normal.quotient_commutative_iff_commutator_le,
      Group.IsPerfect.commutator_eq_top]
    exact fun h => hMtop (top_le_iff.mp h)
  -- The images of `M` under the automorphisms of `E`, numbered by `Fin (Nat.card 𝒦)`.
  let 𝒦 : Set (Subgroup E) := Set.range fun ψ : MulAut E => M.comap (ψ : E →* E)
  let e : 𝒦 ≃ Fin (Nat.card 𝒦) := Finite.equivFin 𝒦
  choose φ hφ using fun j => Set.mem_range.mp (e.symm j).2
  have hK : Function.Injective fun j => M.comap (φ j : E →* E) := fun i j hij =>
    e.symm.injective (Subtype.ext ((hφ i).symm.trans (hij.trans (hφ j))))
  -- Each quotient `E ⧸ M.comap (φ j)` is isomorphic to `E ⧸ M`.
  let c (j : Fin (Nat.card 𝒦)) : E ⧸ M.comap (φ j : E →* E) ≃* E ⧸ M :=
    QuotientGroup.congr _ _ (φ j) (map_comap_eq_self_of_surjective (φ j).surjective M)
  have : ∀ j, IsSimpleGroup (E ⧸ M.comap (φ j : E →* E)) := fun j => (c j).isSimpleGroup
  have : ∀ j, IsCenterless (E ⧸ M.comap (φ j : E →* E)) := fun j => IsCenterless.of_mulEquiv (c j)
  -- The common kernel `C` of the quotient maps is invariant under conjugation by `G`, so its
  -- image in `G` is a normal subgroup of `G` contained in `E`, hence trivial.
  let C : Subgroup E := ⨅ ψ : MulAut E, M.comap (ψ : E →* E)
  have hmemC (x : E) : x ∈ C ↔ ∀ ψ : MulAut E, ψ x ∈ M := mem_iInf
  have hCn : (C.map E.subtype).Normal := ⟨fun y hy g => by
    obtain ⟨x, hx, rfl⟩ := hy
    refine ⟨MulAut.conjNormal g x, (hmemC _).mpr fun ψ => ?_, MulAut.conjNormal_apply g x⟩
    exact (hmemC x).mp hx (ψ * MulAut.conjNormal g)⟩
  have hC : C = ⊥ := by
    rcases hmin _ hCn (map_subtype_le C) with h | h
    · exact (map_eq_bot_iff_of_injective _ E.subtype_injective).mp h
    · refine absurd (eq_top_iff.mpr fun x _ => ?_) hMtop
      have hxC : x ∈ C := by
        rw [map_injective E.subtype_injective (h.trans (E.range_subtype.symm.trans
          (MonoidHom.range_eq_map _)))]
        exact mem_top x
      exact (hmemC x).mp hxC 1
  -- The map from `E` to the product of the quotients is injective, and surjective by the
  -- independence of the simple quotients.
  have hinj : Function.Injective
      (MonoidHom.pi fun j => QuotientGroup.mk' (M.comap (φ j : E →* E))) := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have hxC : x ∈ C := by
      refine (hmemC x).mpr fun ψ => ?_
      obtain ⟨j, hj⟩ : ∃ j, M.comap (φ j : E →* E) = M.comap (ψ : E →* E) :=
        ⟨e ⟨_, ψ, rfl⟩, by rw [hφ, Equiv.symm_apply_apply]⟩
      change x ∈ M.comap (ψ : E →* E)
      rw [← hj, ← QuotientGroup.eq_one_iff]
      exact congrFun hx j
    rwa [hC, mem_bot] at hxC
  have : Nonempty 𝒦 := ⟨⟨M, 1, Subgroup.ext fun _ => Iff.rfl⟩⟩
  exact ⟨{
    n := Nat.card 𝒦
    n_pos := Nat.card_pos
    T := E ⧸ M
    equiv := (MulEquiv.ofBijective _ ⟨hinj, pi_mk'_surjective hK⟩).trans
      (MulEquiv.piCongrRight c) }⟩

end Erdos1162
