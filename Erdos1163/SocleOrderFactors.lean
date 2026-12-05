module

public import Erdos1163.PrimitiveSocleConjugation
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Orders of subnormal subgroups of simple powers

In a finite power `T ^ r` of a centerless simple group `T`, a normal subgroup of a normal subgroup
has order `|T| ^ k` for some `k ≤ r` (`exists_card_subnormal_simple_power`). More generally, if
`M ≅ T ^ r` and `N` is normal in a normal subgroup `P` of the ambient group, then
`|N ⊓ M| = |T| ^ k` for some `k ≤ r` (`exists_card_inf_eq_simple_power`).
-/

@[expose] public section

namespace Erdos1163

open Erdos1162

private theorem normal_of_subnormal_simple_power {T : Type*} [Group T] [IsSimpleGroup T]
    (hT : IsCenterFree T) {r : ℕ} {N P : Subgroup (Fin r → T)}
    (hNP : N ≤ P) (hN : (N.subgroupOf P).Normal) (hP : P.Normal) : N.Normal := by
  classical
  let : IsCenterless T := isCenterless_iff.mpr hT
  let := hP
  refine ⟨fun x hx g => ?_⟩
  let u (i : Fin r) : T := if ∀ y ∈ P, y i = 1 then 1 else g i
  have hu : u ∈ P := (mem_iff_of_normal_pi P u).mpr
    (fun i hi => ite_eq_left hi)
  have he : g * x * g⁻¹ = u * x * u⁻¹ := by
    funext i
    change g i * x i * (g i)⁻¹ = u i * x i * (u i)⁻¹
    by_cases hi : ∀ y ∈ P, y i = 1
    · simp only [u, ite_eq_left hi, hi x (hNP hx), mul_one, mul_inv_cancel, inv_one]
    · rw [show u i = g i from ite_eq_right hi]
  rw [he]
  exact (Subgroup.normal_subgroupOf_iff hNP).mp hN x u hx hu

/-- A normal subgroup of a normal subgroup of a finite power of a centerless
simple group has order equal to a power of the order of that simple group. -/
theorem exists_card_subnormal_simple_power {T : Type*} [Group T] [IsSimpleGroup T] [Finite T]
    (hT : IsCenterFree T) {r : ℕ} {N P : Subgroup (Fin r → T)}
    (hNP : N ≤ P) (hN : (N.subgroupOf P).Normal) (hP : P.Normal) :
    ∃ k ≤ r, Nat.card N = Nat.card T ^ k := by
  classical
  let : IsCenterless T := isCenterless_iff.mpr hT
  let := normal_of_subnormal_simple_power hT hNP hN hP
  let s := (Finset.univ : Finset (Fin r)).filter (fun i => ¬ ∀ y ∈ N, y i = 1)
  have hmem (x : Fin r → T) : x ∈ N ↔ ∀ i ∉ s, x i = 1 := by
    simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using
      mem_iff_of_normal_pi N x
  let e : N ≃ (s → T) :=
    { toFun := fun x i => x.val i.val
      invFun := fun a => ⟨fun i => if hi : i ∈ s then a ⟨i, hi⟩ else 1,
        (hmem _).mpr fun i hi => dite_eq_right hi⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext i
        by_cases hi : i ∈ s
        · exact dite_eq_left hi
        · exact (dite_eq_right hi).trans ((hmem _).mp x.property i hi).symm
      right_inv := fun _ => funext fun i => dite_eq_left i.property }
  refine ⟨s.card, Finset.card_le_univ s |>.trans_eq (Fintype.card_fin r), ?_⟩
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := s), Fintype.card_coe]

/-- Intersecting a depth-two subnormal subgroup with a homogeneous product of
nonabelian simple groups retains a number of factors no larger than its rank. -/
theorem exists_card_inf_eq_simple_power {G T : Type*} [Group G] [Group T] [IsSimpleGroup T]
    [Finite T] (hT : IsCenterFree T) {N P M : Subgroup G} {r : ℕ} (e : M ≃* (Fin r → T))
    (hNP : N ≤ P) (hN : (N.subgroupOf P).Normal) (hP : P.Normal) :
    ∃ k ≤ r, Nat.card ↥(N ⊓ M) = Nat.card T ^ k := by
  let f := M.subtype.comp e.symm.toMonoidHom
  let U := P.comap f
  let V := N.comap f
  have hVU : V ≤ U := Subgroup.comap_mono hNP
  have hV : (V.subgroupOf U).Normal := by
    apply (Subgroup.normal_subgroupOf_iff hVU).mpr
    intro x u hx hu
    change f (u * x * u⁻¹) ∈ N
    rw [map_mul, map_mul, map_inv]
    exact (Subgroup.normal_subgroupOf_iff hNP).mp hN (f x) (f u) hx hu
  obtain ⟨k, hk, hcard⟩ := exists_card_subnormal_simple_power hT hVU hV (hP.comap f)
  have hrange : f.range = M := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr e.symm.surjective,
      ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have hmap : V.map f = N ⊓ M := by rw [Subgroup.map_comap_eq, hrange, inf_comm]
  have hf : Function.Injective f := M.subtype_injective.comp e.symm.injective
  exact ⟨k, hk, (Nat.card_congr ((V.equivMapOfInjective f hf).trans
    (MulEquiv.subgroupCongr hmap)).toEquiv).symm.trans hcard⟩

end Erdos1163

/-- info: 'Erdos1163.exists_card_inf_eq_simple_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.exists_card_inf_eq_simple_power
