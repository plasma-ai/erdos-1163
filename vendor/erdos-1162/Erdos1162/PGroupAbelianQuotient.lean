module

public import Erdos1162.FactorGroupAbelianQuotient
public import Erdos1162.CyclicBlockCoordinateExistence
public import Erdos1162.InvariantSubset
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Sylow
import Erdos1162.SylowRestriction
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Index

/-! Abelian quotients of permutation `p`-groups.

Let `p` be a prime and let `G` be a finite `p`-group acting faithfully on a finite set `Y` of `n`
points. Every abelian quotient `φ : G → A` has `|A| ≤ p^⌊n/p⌋`, and so has the abelianization of
`G`. The proof is by induction on `n`. If the action is intransitive, `Y` splits into invariant
parts `Y₁` and `Y₂`; the kernel `K₁` of the action on `Y₁` acts faithfully on `Y₂`, the group
induced on `Y₁` is a quotient of `G` by `K₁`, and `|A| = |φ(K₁)| |A ⧸ φ(K₁)|`. If the action is
transitive and `n ≥ 2`, cyclic block coordinates of modulus `p` with `m = n / p` blocks give the
block kernel `K` and the transitive `p`-group `π(G)` on the blocks, with `|A ⧸ φ(K)| ≤ p^⌊m/p⌋` by
induction. For `m ≥ 2`, a lift `g` of a central element of order `p` of `π(G)` gives the
homomorphism `k ↦ g k g⁻¹ k⁻¹` of the abelian group `K`, whose image lies in the kernel of `φ`, so
`|φ(K)|` is at most the order of its kernel; the displacement vectors of that kernel are constant
on the `m / p` cycles of the central element, so `|φ(K)| ≤ p^⌊m/p⌋`.

For any finite group `G` acting faithfully on `Y` and an abelian quotient `φ : G → A` onto a
`p`-group, a Sylow `p`-subgroup of `G` maps onto `A`, so again `|A| ≤ p^⌊n/p⌋`. -/

public section

namespace Erdos1162

open Equiv MulAction

universe v w

section InducedGroup

variable {G Y : Type*} [Group G] [MulAction G Y]

/-- For a faithful action, the action homomorphism onto the induced group is injective. -/
theorem toInducedGroup_injective [FaithfulSMul G Y] : Function.Injective (toInducedGroup G Y) :=
  fun _ _ h => FaithfulSMul.eq_of_smul_eq_smul fun y =>
    congrArg (fun σ : inducedGroup G Y => (σ : Perm Y) y) h

end InducedGroup

namespace CyclicBlockCoordinates

variable {X I : Type*} {U : Subgroup (Perm X)} {p : ℕ} [Fact p.Prime] [Finite I]
  (C : CyclicBlockCoordinates U p I)

/-- **Abelian images of the block kernel.** Let `U` have cyclic block coordinates of prime
modulus `p` with at least two blocks, such that the group `π(U)` induced on the blocks is a
transitive `p`-group. Then every homomorphism `φ` from `U` to a commutative group maps the block
kernel `K` onto a group of order at most `p^⌊|I|/p⌋`. -/
theorem card_map_blockKernel_le (hI : 1 < Nat.card I) (hπ : IsPretransitive C.blockPerm.range I)
    (hπp : IsPGroup p C.blockPerm.range) {A : Type*} [Group A] [IsMulCommutative A]
    (φ : U →* A) : Nat.card (C.blockKernel.map φ) ≤ p ^ (Nat.card I / p) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Finite C.blockKernel := Finite.of_injective _ C.displacementVector_injective
  -- A central element `z` of order `p` of the group on the blocks, and a lift `g ∈ U` of it.
  obtain ⟨z, hz, hzp⟩ := exists_central_orderOf_eq_of_isPGroup hI hπ hπp
  obtain ⟨g, hg⟩ := MonoidHom.mem_range.mp z.2
  -- The commutator map `τ(k) = g k g⁻¹ k⁻¹`, a homomorphism of the abelian block kernel.
  let τ : C.blockKernel →* C.blockKernel :=
    { toFun := fun k => MulAut.conjNormal g k * k⁻¹
      map_one' := by simp
      map_mul' := fun k l => by
        simp only [map_mul, mul_inv_rev, mul_assoc]
        congr 1
        exact (mul_assoc _ _ _).symm.trans (mul_comm' _ _) }
  -- `φ` kills the image of `τ`, so `|φ(K)|` is at most the order of the kernel of `τ`.
  have hτφ : τ.range ≤ (φ.comp C.blockKernel.subtype).ker := by
    rintro _ ⟨k, rfl⟩
    rw [MonoidHom.mem_ker]
    show φ ((MulAut.conjNormal g k * k⁻¹ : C.blockKernel) : U) = 1
    rw [Subgroup.coe_mul, MulAut.conjNormal_apply, Subgroup.coe_inv, map_mul, map_mul, map_mul,
      map_inv, map_inv, mul_comm' (φ g)]
    group
  have hτ := Subgroup.card_ker_mul_card_range τ
  have hφK := Subgroup.card_ker_mul_card_range (φ.comp C.blockKernel.subtype)
  rw [MonoidHom.range_comp, Subgroup.range_subtype] at hφK
  have hmap : Nat.card (C.blockKernel.map φ) ≤ Nat.card τ.ker := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.card_pos (α := (φ.comp C.blockKernel.subtype).ker))
    calc _ = Nat.card τ.ker * Nat.card τ.range := by rw [hφK, hτ]
      _ ≤ Nat.card τ.ker * Nat.card (φ.comp C.blockKernel.subtype).ker :=
        Nat.mul_le_mul_left _ (Subgroup.card_le_of_le hτφ)
      _ = _ := mul_comm _ _
  -- The displacement vector of an element of the kernel of `τ` is constant on the orbits of `z`.
  have hfix (k : C.blockKernel) (hk : k ∈ τ.ker) (n : ℤ) (i : I) :
      C.displacement k (((z : Perm I) ^ n) i) = C.displacement k i := by
    have hconj : g * (k : U) * g⁻¹ = k := by
      have h := congrArg Subtype.val (mul_inv_eq_one.mp (MonoidHom.mem_ker.mp hk))
      rwa [MulAut.conjNormal_apply] at h
    have h₁ (i : I) : C.displacement k ((z : Perm I)⁻¹ i) = C.displacement k i := by
      rw [← hg, ← C.displacement_conj g k.2 i, hconj]
    have h₂ (i : I) : C.displacement k ((z : Perm I) i) = C.displacement k i := by
      simpa using (h₁ ((z : Perm I) i)).symm
    induction n using Int.induction_on generalizing i with
    | zero => rw [zpow_zero, Perm.one_apply]
    | succ n ih => rw [zpow_add_one, Perm.mul_apply, ih, h₂]
    | pred n ih => rw [zpow_sub_one, Perm.mul_apply, ih, h₁]
  -- So the kernel of `τ` embeds into the functions on the orbits of `z`, which have `p` points.
  let Q := orbitRel.Quotient (Subgroup.zpowers (z : Perm I)) I
  have hQ : Nat.card I = p * Nat.card Q :=
    (ofCenter (U := C.blockPerm.range) hπ hz hzp Quotient.out Quotient.out_eq').card_eq
  have hinj : Function.Injective fun k : τ.ker =>
      fun q : Q => C.displacement (k : C.blockKernel) q.out := by
    intro k l hkl
    have hδ : C.displacement (k : C.blockKernel) = C.displacement (l : C.blockKernel) := by
      funext i
      obtain ⟨n, hn⟩ := mem_orbit_zpowers_iff.mp
        (Quotient.eq''.mp (Quotient.out_eq' (Quotient.mk'' i : Q)))
      have h := congrFun hkl (Quotient.mk'' i)
      dsimp only at h
      rwa [← hn, hfix _ k.2, hfix _ l.2] at h
    apply Subtype.ext
    apply C.displacementVector_injective
    rw [displacementVector_apply, displacementVector_apply, hδ]
  calc Nat.card (C.blockKernel.map φ) ≤ Nat.card τ.ker := hmap
    _ ≤ Nat.card (Q → ZMod p) := Nat.card_le_card_of_injective _ hinj
    _ = p ^ (Nat.card I / p) := by
      rw [Nat.card_fun, Nat.card_zmod, hQ, Nat.mul_div_cancel_left _ hp.pos]

end CyclicBlockCoordinates

/-- The bound for abelian quotients of `p`-groups, for a group and a set in one universe, by
induction on the number `n` of points. -/
private theorem card_le_pow_aux {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ∀ (Y G : Type v) [Finite Y] [Group G] [MulAction G Y] [FaithfulSMul G Y], Nat.card Y = n →
      IsPGroup p G → ∀ (A : Type w) [Group A] [IsMulCommutative A] (φ : G →* A),
        Function.Surjective φ → Nat.card A ≤ p ^ (n / p) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Y G _ _ _ _ hn hG A _ _ φ hφ
  subst hn
  by_cases htr : IsPretransitive G Y
  swap
  · -- An intransitive action splits into the actions on `Y₁` and on its complement.
    obtain ⟨Y₁, hY₁, hY₂⟩ := exists_subMulAction_of_not_isPretransitive htr
    obtain ⟨χ, hχ, -⟩ :=
      exists_surjective_comp_eq_mk'_comp (toInducedGroup G Y₁) toInducedGroup_surjective φ hφ
    have hK : Nat.card ((restrictionKernel G Y₁).map φ) ≤ p ^ (Nat.card ↥Y₁ᶜ / p) :=
      ih _ (card_compl_lt_card_of_nonempty Y₁) ↥Y₁ᶜ (restrictionKernel G Y₁) rfl
        (hG.to_subgroup _) _ (φ.subgroupMap _) (φ.subgroupMap_surjective _)
    have hQ : Nat.card (A ⧸ (restrictionKernel G Y₁).map φ) ≤ p ^ (Nat.card Y₁ / p) :=
      ih _ (card_lt_card_of_nonempty_compl Y₁) Y₁ (inducedGroup G Y₁) rfl
        (hG.of_surjective _ toInducedGroup_surjective) _ χ hχ
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup ((restrictionKernel G Y₁).map φ)]
    calc _ ≤ p ^ (Nat.card Y₁ / p) * p ^ (Nat.card ↥Y₁ᶜ / p) := Nat.mul_le_mul hQ hK
      _ = p ^ (Nat.card Y₁ / p + Nat.card ↥Y₁ᶜ / p) := (pow_add _ _ _).symm
      _ ≤ p ^ (Nat.card Y / p) := Nat.pow_le_pow_right hp.pos (by
        rw [← card_add_card_compl Y₁]
        exact Nat.div_add_div_le_add_div)
  by_cases hY : Nat.card Y ≤ 1
  · -- On at most one point a faithful group is trivial.
    have : Subsingleton Y := Finite.card_le_one_iff_subsingleton.mp hY
    have : Subsingleton G :=
      ⟨fun g g' => FaithfulSMul.eq_of_smul_eq_smul (α := Y) fun y => Subsingleton.elim _ _⟩
    have : Subsingleton A := hφ.subsingleton
    rw [Nat.card_of_subsingleton (1 : A)]
    exact Nat.one_le_pow _ _ hp.pos
  -- A transitive action on more than one point: pass to the induced permutation group `U`.
  rw [not_le] at hY
  let e : G ≃* inducedGroup G Y :=
    MulEquiv.ofBijective _ ⟨toInducedGroup_injective, toInducedGroup_surjective⟩
  let φU : inducedGroup G Y →* A := φ.comp e.symm.toMonoidHom
  have hφU : Function.Surjective φU := hφ.comp e.symm.surjective
  have hU : IsPGroup p (inducedGroup G Y) := hG.of_surjective _ toInducedGroup_surjective
  -- Cyclic block coordinates of modulus `p`, with the blocks numbered in the universe of `Y`.
  obtain ⟨J, _, hJ⟩ : ∃ J : Type v, Finite J ∧ Nat.card J = Nat.card Y / p :=
    ⟨ULift (Fin (Nat.card Y / p)), inferInstance, by rw [Nat.card_ulift, Nat.card_fin]⟩
  obtain ⟨C, hCt, hCp⟩ := exists_cyclicBlockCoordinates_of_isPGroup hY inferInstance hU J hJ
  have hYJ : Nat.card Y = p * Nat.card J := C.card_eq
  have hJ0 : 0 < Nat.card J := Nat.pos_of_ne_zero fun h => by
    rw [hYJ, h, mul_zero] at hY
    omega
  have hJY : Nat.card J < Nat.card Y := by
    rw [hYJ]
    exact lt_mul_of_one_lt_left hJ0 hp.one_lt
  -- The group on the blocks is a quotient of `U` by the block kernel `K`.
  obtain ⟨χ, hχ, -⟩ := exists_surjective_comp_eq_mk'_comp C.blockPerm.rangeRestrict
    C.blockPerm.rangeRestrict_surjective φU hφU
  have hQ : Nat.card (A ⧸ C.blockPerm.rangeRestrict.ker.map φU) ≤ p ^ (Nat.card J / p) :=
    ih _ hJY J C.blockPerm.range rfl hCp _ χ hχ
  have hK : Nat.card (C.blockPerm.rangeRestrict.ker.map φU) ≤
      p ^ (Nat.card J - Nat.card J / p) := by
    rw [MonoidHom.ker_rangeRestrict]
    rcases (show Nat.card J = 1 ∨ 1 < Nat.card J by omega) with hJ | hJ
    · -- One block: `|φ(K)| ≤ |K| ≤ p`.
      calc Nat.card (C.blockKernel.map φU) ≤ Nat.card C.blockKernel :=
            Nat.card_le_card_of_surjective _ (φU.subgroupMap_surjective _)
        _ ≤ p ^ Nat.card J := C.card_blockKernel_le
        _ = p ^ (Nat.card J - Nat.card J / p) := by rw [hJ, Nat.div_eq_of_lt hp.one_lt]
    · calc Nat.card (C.blockKernel.map φU) ≤ p ^ (Nat.card J / p) :=
            C.card_map_blockKernel_le hJ hCt hCp φU
        _ ≤ p ^ (Nat.card J - Nat.card J / p) := Nat.pow_le_pow_right hp.pos (by
          have h₁ := Nat.div_mul_le_self (Nat.card J) p
          have h₂ := Nat.mul_le_mul_left (Nat.card J / p) hp.two_le
          omega)
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (C.blockPerm.rangeRestrict.ker.map φU),
    hYJ, Nat.mul_div_cancel_left _ hp.pos]
  calc _ ≤ p ^ (Nat.card J / p) * p ^ (Nat.card J - Nat.card J / p) := Nat.mul_le_mul hQ hK
    _ = p ^ Nat.card J := by rw [← pow_add, Nat.add_sub_cancel' (Nat.div_le_self _ _)]

/-- **Abelian quotients of permutation `p`-groups.** Let `p` be a prime and let `G` be a
`p`-group acting faithfully on a finite set `Y` of `n` points. Then every surjective homomorphism
`φ : G → A` onto a commutative group has `|A| ≤ p^⌊n/p⌋`, with `Nat.card` as the cardinality and
`⌊n/p⌋` as truncated division. -/
theorem card_le_pow_of_isPGroup_of_surjective {p : ℕ} [Fact p.Prime] {G Y A : Type*} [Group G]
    [MulAction G Y] [Finite Y] [FaithfulSMul G Y] (hG : IsPGroup p G) [Group A]
    [IsMulCommutative A] (φ : G →* A) (hφ : Function.Surjective φ) :
    Nat.card A ≤ p ^ (Nat.card Y / p) :=
  let e : G ≃* inducedGroup G Y :=
    MulEquiv.ofBijective _ ⟨toInducedGroup_injective, toInducedGroup_surjective⟩
  card_le_pow_aux _ Y (inducedGroup G Y) rfl (hG.of_surjective _ toInducedGroup_surjective) A
    (φ.comp e.symm.toMonoidHom) (hφ.comp e.symm.surjective)

/-- **The abelianization of a permutation `p`-group.** Let `p` be a prime and let `G` be a
`p`-group acting faithfully on a finite set `Y` of `n` points. Then `|G / [G, G]| ≤ p^⌊n/p⌋`. -/
theorem card_abelianization_le_pow_of_isPGroup {p : ℕ} [Fact p.Prime] {G Y : Type*} [Group G]
    [MulAction G Y] [Finite Y] [FaithfulSMul G Y] (hG : IsPGroup p G) :
    Nat.card (Abelianization G) ≤ p ^ (Nat.card Y / p) :=
  card_le_pow_of_isPGroup_of_surjective hG Abelianization.of QuotientGroup.mk_surjective

/-- **Abelian `p`-group quotients of permutation groups.** Let `p` be a prime and let `G` be a
group acting faithfully on a finite set `Y` of `n` points. Then every surjective homomorphism
`φ : G → A` onto a commutative `p`-group has `|A| ≤ p^⌊n/p⌋`: a Sylow `p`-subgroup of `G` maps
onto `A`. -/
theorem card_le_pow_of_surjective_of_isPGroup {p : ℕ} [Fact p.Prime] {G Y A : Type*} [Group G]
    [MulAction G Y] [Finite Y] [FaithfulSMul G Y] [Group A] [IsMulCommutative A] (φ : G →* A)
    (hφ : Function.Surjective φ) (hA : IsPGroup p A) : Nat.card A ≤ p ^ (Nat.card Y / p) := by
  have : Finite G := Finite.of_injective _ (toInducedGroup_injective (G := G) (Y := Y))
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  exact card_le_pow_of_isPGroup_of_surjective P.isPGroup' (φ.comp (P : Subgroup G).subtype)
    (surjective_comp_subtype_sylow hA P hφ)

end Erdos1162
