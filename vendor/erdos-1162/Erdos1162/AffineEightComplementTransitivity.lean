module

public import Erdos1162.PrimitiveAffineComplement
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.NormNum

/-!
# Transitivity of the affine complement in degree eight

An irreducible representation on a binary three-space is transitive on its seven nonzero vectors
(`binary_three_transitive_of_no_invariant_subspace`). For a faithful primitive action of degree
eight with an abelian minimal normal subgroup `N`, the translations form a three-dimensional binary
group (`affine_eight_translation_dimension`), stabilizer-invariant subgroups of `N` are trivial or
all of `N`, and the point stabilizer acts transitively on the seven nonidentity translations
(`affine_eight_complement_transitive_nonidentity`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped BigOperators IsMulCommutative

namespace Erdos1162

/-- An irreducible action on a binary three-space is transitive on its
seven nonzero vectors. A spanning orbit of size three would be a basis
whose sum is a nonzero invariant vector. -/
theorem binary_three_transitive_of_no_invariant_subspace
    {G V : Type} [Group G] [Finite V] [AddCommGroup V] [Module (ZMod 2) V]
    (ρ : Representation (ZMod 2) G V) (hdim : Module.finrank (ZMod 2) V = 3)
    (hirr : ∀ S : Submodule (ZMod 2) V, (∀ g : G, ∀ v : V, v ∈ S → ρ g v ∈ S) → S = ⊥ ∨ S = ⊤)
    (a b : V) (ha : a ≠ 0) (hb : b ≠ 0) : ∃ g : G, ρ g a = b := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let O (v : V) : Set V := Set.range fun g : G => ρ g v
  have hcomp (g h : G) (v : V) : ρ g (ρ h v) = ρ (g*h) v := by rw [map_mul,Module.End.mul_apply]
  have hcancel (g : G) (v : V) : ρ g⁻¹ (ρ g v) = v := by
    rw [hcomp,inv_mul_cancel,map_one,Module.End.one_apply]
  have hne (v : V) (hv : v ≠ 0) : (0:V) ∉ O v := by
    rintro ⟨g,hg⟩
    apply hv
    change ρ g v = 0 at hg
    have h := hcancel g v
    rwa [hg,map_zero,eq_comm] at h
  have hsize (v : V) (hv : v ≠ 0) : 4 ≤ (O v).ncard := by
    by_contra hsmall
    let W := Submodule.span (ZMod 2) (O v)
    have hstable (g : G) : W.map (ρ g) ≤ W := by
      change (Submodule.span (ZMod 2) (O v)).map (ρ g) ≤ W
      rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨h,rfl⟩,rfl⟩
      exact Submodule.subset_span ⟨g*h,(hcomp g h v).symm⟩
    have hvO : v ∈ O v := ⟨1,by change ρ 1 v = v; rw [map_one,Module.End.one_apply]⟩
    have hstable' (g : G) (y : V) (hy : y ∈ W) : ρ g y ∈ W :=
      hstable g (Submodule.mem_map.mpr ⟨y,hy,rfl⟩)
    have hW : W = ⊤ := (hirr W hstable').resolve_left (fun h => by
      have hvW : v ∈ W := Submodule.subset_span hvO
      rw [h,Submodule.mem_bot] at hvW
      exact hv hvW)
    let : Fintype (O v) := Fintype.ofFinite _
    let family (i : O v) : V := i.val
    have hrange : Set.range family = O v := by
      ext z
      exact ⟨fun ⟨i,h⟩ => h ▸ i.property,fun h => ⟨⟨z,h⟩,rfl⟩⟩
    have hspan : Submodule.span (ZMod 2) (Set.range family) = ⊤ := by rwa [hrange]
    have hc := finrank_le_of_span_eq_top hspan
    rw [hdim,Fintype.card_eq_nat_card,Nat.card_coe_set_eq] at hc
    have hcard : Fintype.card (O v) = Module.finrank (ZMod 2) V := by
      rw [hdim,Fintype.card_eq_nat_card,Nat.card_coe_set_eq]
      omega
    have hi := linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge hcard
    let z : V := ∑ i : O v, family i
    have hz : z ≠ 0 := by
      intro h
      have hrel : ∑ i : O v, (1:ZMod 2) • family i = 0 := by simpa only [one_smul,z] using h
      exact one_ne_zero (Fintype.linearIndependent_iff.mp hi _ hrel ⟨v,hvO⟩)
    have hfix (g : G) : ρ g z = z := by
      let perm (g : G) (i : O v) : O v :=
        ⟨ρ g i.val,by
          obtain ⟨h,hh⟩ := i.property
          change ρ h v = i.val at hh
          exact ⟨g*h,by change ρ (g*h) v = ρ g i.val; rw [← hcomp,hh]⟩⟩
      let e : O v ≃ O v := ⟨perm g,perm g⁻¹,
        fun i => Subtype.ext (hcancel g i.val),
        fun i => Subtype.ext (by
          change ρ g (ρ g⁻¹ i.val) = i.val
          rw [hcomp,mul_inv_cancel,map_one,Module.End.one_apply])⟩
      rw [show z = ∑ i : O v, family i by rfl,map_sum]
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    let L := Submodule.span (ZMod 2) ({z} : Set V)
    have hL (g : G) (u : V) (hu : u ∈ L) : ρ g u ∈ L := by
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
      simpa only [map_smul,hfix] using Submodule.smul_mem L c (Submodule.mem_span_singleton_self z)
    rcases hirr L hL with h | h
    · exact hz ((Submodule.mem_bot (R := ZMod 2)).mp (h ▸ Submodule.mem_span_singleton_self z))
    · have hh : Module.finrank (ZMod 2) L = 1 := finrank_span_singleton hz
      rw [h,finrank_top,hdim] at hh
      omega
  have hcardV : Nat.card V = 8 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod,hdim]
    decide
  have hnonzero : (Set.univ \ ({0} : Set V)).ncard = 7 := by
    rw [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _),Set.ncard_univ,hcardV]
  have hcontra : ¬ Disjoint (O a) (O b) := by
    intro h
    have hsub : O a ∪ O b ⊆ Set.univ \ ({0} : Set V) := by
      intro z hz
      refine ⟨Set.mem_univ _,?_⟩
      rintro (rfl : z=0)
      exact hz.elim (hne a ha) (hne b hb)
    have hle := Set.ncard_le_ncard hsub
    rw [hnonzero,Set.ncard_union_eq h] at hle
    have h1 := hsize a ha
    have h2 := hsize b hb
    omega
  obtain ⟨y,⟨g,hr⟩,⟨h,hh⟩⟩ := Set.not_disjoint_iff.mp hcontra
  change ρ g a = y at hr
  change ρ h b = y at hh
  exact ⟨h⁻¹*g,by rw [← hcomp,hr,← hh,hcancel]⟩

/-- The translation subgroup of a primitive affine action of degree eight
is an elementary binary group of dimension three. -/
theorem affine_eight_translation_dimension
    {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X] [FaithfulSMul G X]
    (hP : IsPreprimitive G X) (x : X) (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (hne : N ≠ ⊥) (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hX : Nat.card X = 8) :
    ∃ hpow : ∀ x : N, x^2 = 1, letI := zmodModule hpow
      Module.finrank (ZMod 2) (Additive N) = 3 := by
  have hN : Nat.card N = 8 := (Nat.card_congr (primitive_commutative_normal_eval_equiv hP x N hne)).trans hX
  obtain ⟨p,hp,hdvd,hpow⟩ := exists_prime_forall_pow_eq_one_of_minimal N hne hmin
  replace hpow : ∀ y : N, y^p = 1 := fun y => Subtype.ext (by simpa using hpow y y.2)
  rw [hN,show (8:ℕ) = 2^3 by decide] at hdvd
  have h2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd)).resolve_left hp.ne_one
  subst p
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let := zmodModule hpow
  let : Finite (Additive N) := inferInstanceAs (Finite N)
  let : Module.Finite (ZMod 2) (Additive N) := Module.Finite.of_finite
  have hdim : Module.finrank (ZMod 2) (Additive N) = 3 := by
    have h := primitive_affine_degree_eq_prime_pow_finrank hP x N hne hpow
    rw [hX] at h
    exact le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h.ge)
      ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h.le)
  exact ⟨hpow,hdim⟩

/-- A subgroup of the translations that the point stabilizer maps into itself
is trivial or everything. Its normalizer contains the abelian translations and
the stabilizer, which are complements, so its image in the group is normal. -/
theorem eq_bot_or_eq_top_of_stabilizer_invariant
    {G X : Type} [Group G] [MulAction G X] [FaithfulSMul G X]
    (hP : IsPreprimitive G X) (x : X) (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (hne : N ≠ ⊥) (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) (S : Subgroup N)
    (hS : ∀ (g : stabilizer G x) (y : N), y ∈ S → primitive_affine_complement_action x N g y ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  have hnormal : (S.map N.subtype).Normal := by
    refine ⟨fun t ht g => ?_⟩
    -- Write `g = a * h` with `a ∈ N` and `h` fixing `x`; conjugation by `a` is trivial on `N`.
    obtain ⟨⟨a,h⟩,rfl⟩ := (primitive_affine_isComplement_stabilizer hP x N hne).2 g
    obtain ⟨y,hy,rfl⟩ := ht
    let n := primitive_affine_complement_action x N ⟨h,h.2⟩ y
    have hn : (n : G) = h * y * (h : G)⁻¹ := rfl
    have hc : (a : G) * n = n * a := congrArg Subtype.val (mul_comm (⟨a,a.2⟩ : N) n)
    refine ⟨n,hS _ y hy,?_⟩
    change (n : G) = a * h * y * ((a : G) * h)⁻¹
    calc
      (n : G) = a * n * (a : G)⁻¹ := by rw [hc,mul_inv_cancel_right]
      _ = a * h * y * ((a : G) * h)⁻¹ := by rw [hn]; group
  rcases hmin _ hnormal (Subgroup.map_subtype_le S) with h | h
  · exact Or.inl ((Subgroup.map_eq_bot_iff_of_injective S N.subtype_injective).mp h)
  · refine Or.inr (eq_top_iff.mpr fun y _ => ?_)
    obtain ⟨z,hz,hzy⟩ : (y : G) ∈ S.map N.subtype := by rw [h]; exact y.2
    exact Subtype.ext hzy ▸ hz

/-- The original affine degree-eight complement acts transitively on the
seven nonidentity translations. -/
theorem affine_eight_complement_transitive_nonidentity
    {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X] [FaithfulSMul G X]
    (hP : IsPreprimitive G X) (x : X) (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (hne : N ≠ ⊥) (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hX : Nat.card X = 8) (a b : N) (ha : a ≠ 1) (hb : b ≠ 1) :
    ∃ g : stabilizer G x, primitive_affine_complement_action x N g a = b := by
  obtain ⟨hpow,hdim⟩ := affine_eight_translation_dimension hP x N hne hmin hX
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let := zmodModule hpow
  let : Finite (Additive N) := inferInstanceAs (Finite N)
  let ρ := (conjRepresentation N 2).comp (stabilizer G x).subtype
  have hinv (W : Submodule (ZMod 2) (Additive N))
      (hW : ∀ (g : stabilizer G x) (v : Additive N), v ∈ W → ρ g v ∈ W) : W = ⊥ ∨ W = ⊤ := by
    let S := W.toAddSubgroup.toSubgroup'
    rcases eq_bot_or_eq_top_of_stabilizer_invariant hP x N hne hmin S (fun g y hy =>
      hW g (Additive.ofMul y) hy) with h | h
    · left
      apply le_bot_iff.mp
      intro v hv
      have ht : v.toMul ∈ S := hv
      rw [h,Subgroup.mem_bot] at ht
      exact (Submodule.mem_bot (R := ZMod 2)).mpr (Additive.toMul.injective ht)
    · right
      apply top_unique
      intro v _
      change v.toMul ∈ S
      rw [h]
      exact Subgroup.mem_top _
  obtain ⟨g,hg⟩ := binary_three_transitive_of_no_invariant_subspace ρ hdim hinv
    (Additive.ofMul a) (Additive.ofMul b) (fun h => ha (Additive.ofMul.injective h))
    (fun h => hb (Additive.ofMul.injective h))
  exact ⟨g,Additive.ofMul.injective hg⟩

end Erdos1162

/-- info: 'Erdos1162.affine_eight_complement_transitive_nonidentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.affine_eight_complement_transitive_nonidentity
