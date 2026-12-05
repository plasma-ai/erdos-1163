module

public import Erdos1162.OrbitDeletion
public import Mathlib.GroupTheory.GroupAction.Jordan

/-!
# Point stabilizer comparators and Jordan's criterion

`pointStabilizerComparator U x` is the stabilizer of `x` in `U ≤ S_w` acting faithfully on the other
`w - 1` labels; it maps onto `U ⧸ M` for every transitive normal `M`
(`quotient_has_point_stabilizer_comparator`). By Jordan's criterion, a primitive group is
`2`-transitive when the pointwise stabilizer of the complement of a proper subset with at least two
points is transitive on it (`primitive_two_transitive_of_fixing_complement`). So for primitive `U`
no marked local action of the comparator on `2 ≤ v < w - 1` labels has a transitive local kernel
(`pointStabilizerComparator_no_transitive_proper_localKernel`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

/-- The actual action of the point stabilizer has one label for each
point other than the fixed point. -/
noncomputable def pointStabilizerComplementEquiv {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (x : Fin w) :
    SubMulAction.ofStabilizer U x ≃ Fin (w-1) :=
  Finite.equivFinOfCardEq (by rw [SubMulAction.nat_card_ofStabilizer_eq,Nat.card_fin])

noncomputable def pointStabilizerLabel {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (x : Fin w) : Fin (w-1) ↪ Fin w :=
  (pointStabilizerComplementEquiv U x).symm.toEmbedding.trans
    (Function.Embedding.subtype _)

theorem pointStabilizerLabel_ne {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (x : Fin w) (i : Fin (w-1)) :
    pointStabilizerLabel U x i ≠ x :=
  ((pointStabilizerComplementEquiv U x).symm i).property

private theorem pointStabilizerLabel_equiv_apply {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (x : Fin w) (y : SubMulAction.ofStabilizer U x) :
    pointStabilizerLabel U x (pointStabilizerComplementEquiv U x y) = y.val :=
  congrArg Subtype.val ((pointStabilizerComplementEquiv U x).symm_apply_apply y)

noncomputable def pointStabilizerAction {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (x : Fin w) :
    stabilizer U x →* Perm (Fin (w-1)) :=
  (pointStabilizerComplementEquiv U x).permCongrHom.toMonoidHom.comp
    (MulAction.toPermHom (stabilizer U x) (SubMulAction.ofStabilizer U x))

theorem pointStabilizerAction_apply {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (x : Fin w)
    (g : stabilizer U x) (i : Fin (w-1)) :
    g.val • pointStabilizerLabel U x i =
      pointStabilizerLabel U x (pointStabilizerAction U x g i) := by
  let e := pointStabilizerComplementEquiv U x
  change (g • e.symm i : SubMulAction.ofStabilizer U x).val =
    (e.symm (e (g • e.symm i))).val
  rw [e.symm_apply_apply]

theorem pointStabilizerAction_injective {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (x : Fin w) :
    Function.Injective (pointStabilizerAction U x) := by
  intro g h he
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro y
  by_cases hy : y = x
  · subst y
    exact g.property.trans h.property.symm
  · let a : SubMulAction.ofStabilizer U x := ⟨y,hy⟩
    let i := pointStabilizerComplementEquiv U x a
    have hi : pointStabilizerLabel U x i = y := pointStabilizerLabel_equiv_apply U x a
    change g.val • y = h.val • y
    rw [← hi,pointStabilizerAction_apply,pointStabilizerAction_apply,he]

/-- The literal point stabilizer on its complementary labels. -/
noncomputable def pointStabilizerComparator {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (x : Fin w) : Subgroup (Perm (Fin (w-1))) :=
  (pointStabilizerAction U x).range

/-- A transitive normal subgroup makes the literal point stabilizer
surject onto the quotient. -/
theorem quotient_has_point_stabilizer_comparator {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (x : Fin w) (M : Subgroup U) [M.Normal]
    [IsPretransitive M (Fin w)] :
    ∃ p : pointStabilizerComparator U x →* U ⧸ M, Function.Surjective p := by
  let q := QuotientGroup.mk' M
  let K := stabilizer U x
  have hq : Function.Surjective (q.comp K.subtype) := by
    intro t
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective M t
    obtain ⟨m,hm⟩ := MulAction.exists_smul_eq M x (g • x)
    change (m.val : U) • x = g • x at hm
    have hmem : m.val⁻¹ * g ∈ K := by
      change (m.val⁻¹ * g) • x = x
      rw [mul_smul,← hm,inv_smul_smul]
    refine ⟨⟨m.val⁻¹ * g,hmem⟩,?_⟩
    have hmq : q m.val = 1 := (QuotientGroup.eq_one_iff m.val).mpr m.property
    change q (m.val⁻¹ * g) = q g
    rw [map_mul,map_inv,hmq,inv_one,one_mul]
  let e := MonoidHom.ofInjective (pointStabilizerAction_injective U x)
  exact ⟨(q.comp K.subtype).comp e.symm.toMonoidHom,hq.comp e.symm.surjective⟩

/-- Jordan's criterion applied to a transitive action with the complement
fixed pointwise. -/
theorem primitive_two_transitive_of_fixing_complement {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w))
    (B : Set (Fin w)) (h₂ : 2 ≤ B.ncard) (hproper : B.ncard < w)
    (htrans : IsPretransitive (fixingSubgroup U Bᶜ) (SubMulAction.ofFixingSubgroup U Bᶜ)) :
    IsMultiplyPretransitive U (Fin w) 2 := by
  have hcard : B.ncard + Bᶜ.ncard = w := by
    simpa only [Nat.card_fin] using Set.ncard_add_ncard_compl B
  exact hU.is_two_pretransitive (s := Bᶜ) (n := Bᶜ.ncard-1)
    (by omega) (by rw [Nat.card_fin]; omega) htrans

/-- A proper invariant subset of the point stabilizer cannot be
transitive under the permutations fixing its exterior pointwise. -/
theorem primitive_no_independently_transitive_proper_suborbit {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w))
    (x : Fin w) (B : Set (Fin w)) (hx : x ∉ B) (h₂ : 2 ≤ B.ncard)
    (hproper : B.ncard < w-1)
    (hstable : ∀ (g : stabilizer U x) {y : Fin w}, y ∈ B → g.val • y ∈ B)
    (htrans : IsPretransitive (fixingSubgroup U Bᶜ) (SubMulAction.ofFixingSubgroup U Bᶜ)) :
    False := by
  have htwo := primitive_two_transitive_of_fixing_complement U hU B h₂ (by omega) htrans
  obtain ⟨y,hy⟩ := (Set.ncard_pos (s := B)).mp (show 0 < B.ncard by omega)
  have hz : ∃ z : Fin w, z ≠ x ∧ z ∉ B := by
    by_contra! hn
    have hsub : ({x} : Set (Fin w))ᶜ ⊆ B := fun z hz =>
      hn z (by simpa only [Set.mem_compl_iff,Set.mem_singleton_iff] using hz)
    have hcard := Set.ncard_le_ncard hsub
    rw [Set.ncard_compl,Set.ncard_singleton,Nat.card_fin] at hcard
    exact (not_le_of_gt hproper) hcard
  obtain ⟨z,hzx,hzB⟩ := hz
  have hxy : x ≠ y := fun h => hx (h.symm ▸ hy)
  obtain ⟨g,hgx,hgy⟩ := is_two_pretransitive_iff.mp htwo hxy hzx.symm
  exact hzB (hgy ▸ hstable ⟨g,hgx⟩ hy)

/-- The obstruction applies to a marked local action in the literal
point stabilizer. The local kernel supplies the exterior-fixed lifts. -/
theorem pointStabilizerComparator_no_transitive_proper_localKernel
    {w v : ℕ} (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w))
    (x : Fin w) (u : Fin v ↪ Fin (w-1)) (V : Subgroup (Perm (Fin v)))
    (hlocal : InducesLocalAction (pointStabilizerComparator U x) u V)
    (h₂ : 2 ≤ v) (hproper : v < w-1)
    (hkernel : IsPretransitive (localKernel (pointStabilizerComparator U x) u V) (Fin v)) :
    False := by
  let label := pointStabilizerLabel U x
  let B : Set (Fin w) := Set.range (u.trans label)
  have hcard : B.ncard = v := by
    rw [Set.ncard_range_of_injective (u.trans label).injective,Nat.card_fin]
  have hx : x ∉ B := by
    rintro ⟨i,hi⟩
    exact pointStabilizerLabel_ne U x (u i) hi
  have hstable (g : stabilizer U x) {y : Fin w} (hy : y ∈ B) : g.val • y ∈ B := by
    obtain ⟨i,rfl⟩ := hy
    obtain ⟨l,hl⟩ := hlocal.1 (pointStabilizerAction U x g) ⟨g,rfl⟩
    refine ⟨l.val i,?_⟩
    change label (u (l.val i)) = g.val • label (u i)
    rw [pointStabilizerAction_apply,hl]
  have ht : IsPretransitive (fixingSubgroup U Bᶜ) (SubMulAction.ofFixingSubgroup U Bᶜ) := by
    classical
    constructor
    intro a b
    have ha : a.val ∈ B := by
      simpa only [SubMulAction.mem_ofFixingSubgroup_iff,Set.mem_compl_iff,not_not]
        using a.property
    have hb : b.val ∈ B := by
      simpa only [SubMulAction.mem_ofFixingSubgroup_iff,Set.mem_compl_iff,not_not]
        using b.property
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    obtain ⟨m,hm⟩ := hkernel.exists_smul_eq i j
    let p : Perm (Fin (w-1)) := Perm.viaEmbeddingHom u m.val.val
    have hp : p ∈ pointStabilizerComparator U x := m.property
    obtain ⟨g,hg⟩ := hp
    have hgfix : g.val ∈ fixingSubgroup U Bᶜ := by
      apply (mem_fixingSubgroup_iff U).mpr
      intro y hy
      by_cases hyx : y = x
      · subst y
        exact g.property
      · let a : SubMulAction.ofStabilizer U x := ⟨y,hyx⟩
        let k := pointStabilizerComplementEquiv U x a
        have hky : label k = y := pointStabilizerLabel_equiv_apply U x a
        have hku : k ∉ Set.range u := by
          rintro ⟨l,hl⟩
          exact hy ⟨l,(congrArg label hl).trans hky⟩
        rw [← hky,pointStabilizerAction_apply,hg]
        change label (Perm.viaEmbeddingHom u m.val.val k) = label k
        rw [Perm.viaEmbeddingHom_apply,Perm.viaEmbedding_apply_of_notMem _ _ _ hku]
    refine ⟨⟨g.val,hgfix⟩,Subtype.ext ?_⟩
    change g.val • a.val = b.val
    change label (u i) = a.val at hi
    change label (u j) = b.val at hj
    rw [← hi,← hj,pointStabilizerAction_apply,hg]
    change label (Perm.viaEmbeddingHom u m.val.val (u i)) = label (u j)
    rw [Perm.viaEmbeddingHom_apply,Perm.viaEmbedding_apply]
    exact congrArg (label ∘ u) hm
  exact primitive_no_independently_transitive_proper_suborbit U hU x B hx
    (hcard.symm ▸ h₂) (hcard.symm ▸ hproper) hstable ht

/-- info: 'Erdos1162.pointStabilizerComparator_no_transitive_proper_localKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pointStabilizerComparator_no_transitive_proper_localKernel

/-- info: 'Erdos1162.quotient_has_point_stabilizer_comparator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quotient_has_point_stabilizer_comparator

end Erdos1162
