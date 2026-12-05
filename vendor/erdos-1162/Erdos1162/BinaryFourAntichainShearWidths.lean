module

public import Erdos1162.ShearFamilies
public import Erdos1162.TwoLayerChains
public import Erdos1162.BinaryFourQuadraticAntichain
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi

/-! Ordered leading-label chains for the quadratic and opposite-triangle shear families. -/

set_option autoImplicit false

@[expose] public section

namespace Erdos1162.BinaryFourAntichainShearWidths

open AlgebraicNormalForm BinaryFourQuadraticAntichain

/-- The quadratic family `𝒜_{m,n}` of shear sets that excludes two pairs: the sets of variables
with at most one element, and the two-element sets other than `S(m)` and `S(n)`. It is the
quadratic family `𝒜^P` of the labels `P` with two variables other than `m` and `n`
(`quadraticShearFamilyExcluding_eq_quadraticShearFamilyOfLabels`). -/
def quadraticShearFamilyExcluding (m n : Fin 16) : Finset (Finset (Fin 4)) :=
  Finset.univ.filter fun T => T.card ≤ 1 ∨ T.card = 2 ∧ T ≠ digitSet m ∧ T ≠ digitSet n

/-- A set lies in `𝒜_{m,n}` iff it has at most one element, or it has two elements and differs
from `S(m)` and `S(n)`. -/
theorem mem_quadraticShearFamilyExcluding {m n : Fin 16} {T : Finset (Fin 4)} :
    T ∈ quadraticShearFamilyExcluding m n ↔
      T.card ≤ 1 ∨ T.card = 2 ∧ T ≠ digitSet m ∧ T ≠ digitSet n := by
  simp [quadraticShearFamilyExcluding]

/-- The family `𝒜_{m,n}` is the quadratic family `𝒜^P` of the labels `P` with two variables
other than `m` and `n`. -/
theorem quadraticShearFamilyExcluding_eq_quadraticShearFamilyOfLabels (m n : Fin 16) :
    quadraticShearFamilyExcluding m n = quadraticShearFamilyOfLabels (quadraticMasks \ {m, n}) := by
  ext T
  rw [mem_quadraticShearFamilyExcluding,mem_quadraticShearFamilyOfLabels]
  refine or_congr_right ⟨fun ⟨hT,hm,hn⟩ => ?_,fun ⟨q,hq,hqT⟩ => ?_⟩
  · refine ⟨ofDigitSet T,Finset.mem_sdiff.mpr ⟨?_,?_⟩,digitSet_ofDigitSet T⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [digitSet_ofDigitSet]; exact hT⟩
    · rw [Finset.mem_insert,Finset.mem_singleton]
      rintro (h | h)
      · exact hm (by rw [← h,digitSet_ofDigitSet])
      · exact hn (by rw [← h,digitSet_ofDigitSet])
  · obtain ⟨hq,hqmn⟩ := Finset.mem_sdiff.mp hq
    rw [Finset.mem_insert,Finset.mem_singleton,not_or] at hqmn
    rw [← hqT]
    exact ⟨(Finset.mem_filter.mp hq).2,fun h => hqmn.1 (digitSet_inj.mp h),
      fun h => hqmn.2 (digitSet_inj.mp h)⟩

/-- A chain colouring of the positions for the family `𝒜_{m,n}` whose excluded pairs share a
variable, `S(m) = {0, 1}` and `S(n) = {0, 2}`: two-layer monomials whose positions have the same
colour are comparable under the raising relation for `𝒜_{3,5}`. -/
def sharedVariableChainColouring : Fin 32 → Fin 7 :=
  ![5, 2, 4, 0, 3, 1, 4, 0, 5, 2, 5, 5, 3, 1, 3, 1,
    2, 0, 4, 5, 3, 0, 1, 5, 2, 2, 4, 4, 3, 2, 1, 0]

/-- A chain colouring of the positions for the family `𝒜_{m,n}` whose excluded pairs are
disjoint, `S(m) = {0, 1}` and `S(n) = {2, 3}`: two-layer monomials whose positions have the same
colour are comparable under the raising relation for `𝒜_{3,12}`. -/
def disjointPairChainColouring : Fin 32 → Fin 7 :=
  ![3, 0, 1, 5, 4, 2, 1, 5, 3, 0, 3, 0, 4, 4, 3, 0,
    1, 2, 1, 5, 3, 2, 0, 5, 4, 4, 1, 4, 3, 2, 1, 0]

private theorem orderedChains_of_comparable (A : Finset (Finset (Fin 4))) {k : ℕ}
    (c : TwoLayerMonomial → Fin k) (hc : ∀ a b : TwoLayerMonomial, c a = c b → RaisingRelation A a b ∨ RaisingRelation A b a) :
    ∃ chain : Fin 32 → Fin k, ∀ a b : TwoLayerMonomial,
      TwoLayerMonomial.positionEquiv b ≤ TwoLayerMonomial.positionEquiv a → chain (TwoLayerMonomial.positionEquiv a) = chain (TwoLayerMonomial.positionEquiv b) → RaisingRelation A a b := by
  refine ⟨fun a => c (TwoLayerMonomial.positionEquiv.symm a),?_⟩
  intro a b hba he
  have heq : c a = c b := by simpa only [Equiv.symm_apply_apply] using he
  exact raisingRelation_of_position_le (hc a b heq) hba

private theorem raises_mono {A B : Finset (Finset (Fin 4))}
    (h : A ⊆ B) (a b : TwoLayerMonomial) (hab : RaisingRelation A a b) : RaisingRelation B a b := by
  rcases a with ⟨l,a⟩
  rcases b with ⟨r,b⟩
  cases l <;> cases r
  · exact hab
  · exact hab
  · exact h hab
  · exact hab

private def relabel (p : Equiv.Perm (Fin 4)) (a : TwoLayerMonomial) : TwoLayerMonomial :=
  (a.1,ofDigitSet ((digitSet a.2).map p.toEmbedding))

private theorem support_relabel (p : Equiv.Perm (Fin 4)) (a : TwoLayerMonomial) :
    digitSet (relabel p a).2 = (digitSet a.2).map p.toEmbedding := digitSet_ofDigitSet _

/-- Permuting the variables in the raising relation: let `q` act on indices by
`S(q · a) = q(S(a))` and on two-layer monomials by `q · (ℓ, a) = (ℓ, q · a)`. If `q(T) ∈ 𝒜'` iff
`T ∈ 𝒜` for every set `T` of variables, then `q · m ⪰_{𝒜'} q · m'` iff `m ⪰_𝒜 m'`. -/
private theorem raisingRelation_relabel_iff (p : Equiv.Perm (Fin 4)) {A B : Finset (Finset (Fin 4))}
    (h : ∀ T : Finset (Fin 4), T.map p.toEmbedding ∈ B ↔ T ∈ A) (a b : TwoLayerMonomial) :
    RaisingRelation B (relabel p a) (relabel p b) ↔ RaisingRelation A a b := by
  rcases a with ⟨l,a⟩
  rcases b with ⟨r,b⟩
  cases l <;> cases r
  · show digitSet (relabel p (.lower, b)).2 ⊆ digitSet (relabel p (.lower, a)).2 ↔ _
    rw [support_relabel,support_relabel]
    exact Finset.map_subset_map
  · exact Iff.rfl
  · show digitSet (relabel p (.lower, b)).2 \ digitSet (relabel p (.upper, a)).2 ∈ B ↔ _
    rw [support_relabel,support_relabel,← Finset.map_sdiff]
    exact h _
  · show digitSet (relabel p (.upper, b)).2 ⊆ digitSet (relabel p (.upper, a)).2 ↔ _
    rw [support_relabel,support_relabel]
    exact Finset.map_subset_map

/-- Permuting the variables in a triangle family: `q(T) ∈ 𝒜^△_{q(k)}` iff `T ∈ 𝒜^△_k`. -/
private theorem map_mem_triangleShearFamily_iff (p : Equiv.Perm (Fin 4)) (k : Fin 4)
    (T : Finset (Fin 4)) :
    T.map p.toEmbedding ∈ triangleShearFamily (p k) ↔ T ∈ triangleShearFamily k := by
  have hsingle : T.map p.toEmbedding = {p k} ↔ T = {k} := by
    rw [← Finset.map_inj (f := p.toEmbedding) (s₂ := {k}),Finset.map_singleton]
    rfl
  rw [mem_triangleShearFamily,mem_triangleShearFamily,hsingle,Finset.card_map,
    Finset.mem_map_equiv,Equiv.symm_apply_apply]

private theorem sharedVariableChainColouring_comparable : ∀ a b : TwoLayerMonomial,
    sharedVariableChainColouring (TwoLayerMonomial.positionEquiv a) = sharedVariableChainColouring (TwoLayerMonomial.positionEquiv b) →
      RaisingRelation (quadraticShearFamilyExcluding 3 5) a b ∨ RaisingRelation (quadraticShearFamilyExcluding 3 5) b a := by
  decide +kernel

private theorem disjointPairChainColouring_comparable : ∀ a b : TwoLayerMonomial,
    disjointPairChainColouring (TwoLayerMonomial.positionEquiv a) = disjointPairChainColouring (TwoLayerMonomial.positionEquiv b) →
      RaisingRelation (quadraticShearFamilyExcluding 3 12) a b ∨ RaisingRelation (quadraticShearFamilyExcluding 3 12) b a := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem missing_pair_relabel : ∀ m n : Fin 16,
    m ∈ quadraticMasks → n ∈ quadraticMasks → m ≠ n →
    ∃ f : Fin 4 → Fin 4, (∀ i j, f i = f j → i = j) ∧
      (digitSet m).image f = digitSet 3 ∧
      ((digitSet n).image f = digitSet 5 ∨ (digitSet n).image f = digitSet 12) := by decide +kernel

private theorem quadraticShearFamilyExcluding_relabel_iff (p : Equiv.Perm (Fin 4)) (m n m' n' : Fin 16)
    (hm : (digitSet m).map p.toEmbedding = digitSet m')
    (hn : (digitSet n).map p.toEmbedding = digitSet n') (s : Finset (Fin 4)) :
    s.map p.toEmbedding ∈ quadraticShearFamilyExcluding m' n' ↔
      s ∈ quadraticShearFamilyExcluding m n := by
  simp only [mem_quadraticShearFamilyExcluding,Finset.card_map,←hm,←hn,
    (Finset.map_injective p.toEmbedding).ne_iff]

private theorem exists_chain_quadraticShearFamilyExcluding (m n : Fin 16)
    (hm : m ∈ quadraticMasks) (hn : n ∈ quadraticMasks) (hne : m ≠ n) :
    ∃ chain : Fin 32 → Fin 7, ∀ a b : TwoLayerMonomial,
      TwoLayerMonomial.positionEquiv b ≤ TwoLayerMonomial.positionEquiv a → chain (TwoLayerMonomial.positionEquiv a) = chain (TwoLayerMonomial.positionEquiv b) →
        RaisingRelation (quadraticShearFamilyExcluding m n) a b := by
  obtain ⟨f,hf,hfm,hfn⟩ := missing_pair_relabel m n hm hn hne
  let p := Equiv.ofBijective f (Function.Injective.bijective_of_finite (show Function.Injective f from hf))
  have hp : (digitSet m).map p.toEmbedding = digitSet 3 := by
    rw [Finset.map_eq_image]
    exact hfm
  have hcase (k : Fin 16) (hk : (digitSet n).map p.toEmbedding = digitSet k)
      (c : Fin 32 → Fin 7) (hc : ∀ a b : TwoLayerMonomial, c (TwoLayerMonomial.positionEquiv a) = c (TwoLayerMonomial.positionEquiv b) →
        RaisingRelation (quadraticShearFamilyExcluding 3 k) a b ∨ RaisingRelation (quadraticShearFamilyExcluding 3 k) b a) :
      ∃ chain : Fin 32 → Fin 7, ∀ a b : TwoLayerMonomial,
        TwoLayerMonomial.positionEquiv b ≤ TwoLayerMonomial.positionEquiv a → chain (TwoLayerMonomial.positionEquiv a) = chain (TwoLayerMonomial.positionEquiv b) →
          RaisingRelation (quadraticShearFamilyExcluding m n) a b := by
    apply orderedChains_of_comparable (quadraticShearFamilyExcluding m n) (fun a => c (TwoLayerMonomial.positionEquiv (relabel p a)))
    intro a b hab
    have ht := raisingRelation_relabel_iff p
      (quadraticShearFamilyExcluding_relabel_iff p m n 3 k hp hk)
    rcases hc _ _ hab with ha | hb
    · exact Or.inl ((ht a b).mp ha)
    · exact Or.inr ((ht b a).mp hb)
  rcases hfn with h | h
  · exact hcase 5 (by rw [Finset.map_eq_image]; exact h) sharedVariableChainColouring
      sharedVariableChainColouring_comparable
  · exact hcase 12 (by rw [Finset.map_eq_image]; exact h) disjointPairChainColouring
      disjointPairChainColouring_comparable

/-- Four quadratic shears and all smaller shears admit seven ordered chains
of two-layer labels. The order is the original numeric leading-label order. -/
theorem exists_ordered_quadratic_chains (Q : Finset (Fin 16))
    (hQ : Q ⊆ quadraticMasks) (hcard : 4 ≤ Q.card) :
    ∃ chain : Fin 32 → Fin 7, ∀ a b : TwoLayerMonomial,
      TwoLayerMonomial.positionEquiv b ≤ TwoLayerMonomial.positionEquiv a → chain (TwoLayerMonomial.positionEquiv a) = chain (TwoLayerMonomial.positionEquiv b) →
        RaisingRelation (quadraticShearFamilyOfLabels Q) a b := by
  classical
  obtain ⟨T,hTQ,hTc⟩ := Finset.exists_subset_card_eq hcard
  let D := quadraticMasks \ T
  have hDc : D.card = 2 := by
    rw [show D = quadraticMasks \ T from rfl,Finset.card_sdiff_of_subset (hTQ.trans hQ),
      hTc,quadraticMasks_card]
  obtain ⟨m,n,hmn,he⟩ := Finset.card_eq_two.mp hDc
  have hmD : m ∈ D := by rw [he]; simp
  have hnD : n ∈ D := by rw [he]; simp
  have hm := (Finset.mem_sdiff.mp hmD).1
  have hn := (Finset.mem_sdiff.mp hnD).1
  have hcover : quadraticMasks \ {m, n} ⊆ Q := by
    rw [←he,show D = quadraticMasks \ T from rfl,Finset.sdiff_sdiff_eq_self (hTQ.trans hQ)]
    exact hTQ
  have hallowed : quadraticShearFamilyExcluding m n ⊆ quadraticShearFamilyOfLabels Q := by
    intro s hs
    rw [quadraticShearFamilyExcluding_eq_quadraticShearFamilyOfLabels,
      mem_quadraticShearFamilyOfLabels] at hs
    rw [mem_quadraticShearFamilyOfLabels]
    rcases hs with h | ⟨a,ha,has⟩
    · exact Or.inl h
    · exact Or.inr ⟨a,hcover ha,has⟩
  obtain ⟨c,hc⟩ := exists_chain_quadraticShearFamilyExcluding m n hm hn hmn
  exact ⟨c,fun a b hba heq => raises_mono hallowed a b (hc a b hba heq)⟩

/-- An opposite-triangle family admits six ordered chains. Relabeling is used
only to verify comparability, so the chain directions use the original order. -/
theorem exists_ordered_triangle_chains (i : Fin 4) :
    ∃ chain : Fin 32 → Fin 6, ∀ a b : TwoLayerMonomial,
      TwoLayerMonomial.positionEquiv b ≤ TwoLayerMonomial.positionEquiv a → chain (TwoLayerMonomial.positionEquiv a) = chain (TwoLayerMonomial.positionEquiv b) →
        RaisingRelation (triangleShearFamily i) a b := by
  let p := Equiv.swap i (0 : Fin 4)
  have hi : p i = 0 := Equiv.swap_apply_left _ _
  apply orderedChains_of_comparable (triangleShearFamily i)
    (fun a => AlgebraicNormalForm.commonChain (relabel p a))
  intro a b he
  have hr := raisingRelation_relabel_iff p (A := triangleShearFamily i) (B := commonShearFamily)
    (fun T => by
      rw [← triangleShearFamily_zero,← hi]
      exact map_mem_triangleShearFamily_iff p i T)
  rcases raisingRelation_or_raisingRelation_of_commonChain_eq he with hab | hba
  · exact Or.inl ((hr a b).mp hab)
  · exact Or.inr ((hr b a).mp hba)

/-- Four incomparable actual supports either are all singleton supports,
or supply a shear family whose original labels admit seven ordered chains. -/
theorem exists_ordered_shear_chains_of_four_le_card
    (Actual : Fin 16 → Prop)
    (hdown : ∀ a b : Fin 16, digitSet b ⊆ digitSet a → Actual a → Actual b)
    (L : Finset (Fin 16))
    (hanti : IsAntichain (fun a b => digitSet a ⊆ digitSet b) (L : Set (Fin 16)))
    (hcard : 4 ≤ L.card) (hActual : ∀ a ∈ L, Actual a) :
    (∀ a ∈ L, (digitSet a).card = 1) ∨
      (∃ A : Finset (Finset (Fin 4)), (∀ b : Fin 16, digitSet b ∈ A → Actual b) ∧
        ∃ chain : Fin 32 → Fin 7, ∀ a b : TwoLayerMonomial,
          TwoLayerMonomial.positionEquiv b ≤ TwoLayerMonomial.positionEquiv a → chain (TwoLayerMonomial.positionEquiv a) = chain (TwoLayerMonomial.positionEquiv b) →
            RaisingRelation A a b) := by
  rcases shearFamily_cases_of_isAntichain (G := {a | Actual a}) (Y := L)
      (fun a ha b hb => hdown a b hb ha) (fun a ha => hActual a ha) hcard hanti with h | h | h
  · exact Or.inl h
  · obtain ⟨P,hP4,hP2,hActualP⟩ := h
    exact Or.inr ⟨quadraticShearFamilyOfLabels P,hActualP,exists_ordered_quadratic_chains P
      (fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hP2 q hq⟩) hP4⟩
  · obtain ⟨i,hActuali⟩ := h
    obtain ⟨chain,hchain⟩ := exists_ordered_triangle_chains i
    refine Or.inr ⟨triangleShearFamily i,hActuali,fun a => Fin.castLE (by decide) (chain a),?_⟩
    intro a b hba he
    exact hchain a b hba (Fin.ext (congrArg (fun x : Fin 7 => x.val) he))

/-- info: 'Erdos1162.BinaryFourAntichainShearWidths.exists_ordered_shear_chains_of_four_le_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_ordered_shear_chains_of_four_le_card

/-- info: 'Erdos1162.BinaryFourAntichainShearWidths.exists_ordered_quadratic_chains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_ordered_quadratic_chains

/-- info: 'Erdos1162.BinaryFourAntichainShearWidths.exists_ordered_triangle_chains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_ordered_triangle_chains

end Erdos1162.BinaryFourAntichainShearWidths
