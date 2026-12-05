module

public import Erdos1162.LeadingMonomials

/-! The raising relation on two-layer monomials and its realization by moves.

The thirty-two two-layer monomials `(ℓ, a)` sit at the positions `a` (lower layer) and
`16 + a` (upper layer) of a stacked vector. For a family `𝒜` of shear sets, a two-layer
monomial can be raised to another within its layer when the variables of the second
form a subset of those of the first, and from the upper layer to the lower one when
the variables added form a set of `𝒜`. Positions decrease along the raising relation,
so it is antisymmetric. Two kinds of move act on two-layer monomials: the deletion
`d_i` erases a variable `i`, and the shear `s_q` moves an upper monomial to the lower
layer and adds the variables of `q`, a set of `𝒜` disjoint from it. Every raising step
is the result of a word of moves: a shear for a change of layer, then deletions.

The common family `𝒜_c` and the quadratic families `𝒜_Q` of shear sets are the two
kinds used for chains of two-layer monomials. -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.AlgebraicNormalForm

section Positions

namespace TwoLayerMonomial

/-- As an integer, the position of `(lower, a)` is `a`. -/
theorem val_position_lower (a : Fin 16) : (position (.lower, a)).val = a.val :=
  rfl

/-- As an integer, the position of `(upper, a)` is `16 + a`. -/
theorem val_position_upper (a : Fin 16) : (position (.upper, a)).val = 16 + a.val :=
  rfl

/-- The positions as a bijection from the thirty-two two-layer monomials onto `Fin (16 + 16)`:
`(lower, a)` is at `a` and `(upper, a)` at `16 + a`. -/
def positionEquiv : TwoLayerMonomial ≃ Fin (16 + 16) where
  toFun := position
  invFun := Fin.addCases (motive := fun _ => TwoLayerMonomial) (fun a => (.lower, a))
    (fun a => (.upper, a))
  left_inv m := by
    obtain ⟨ℓ, a⟩ := m
    cases ℓ
    · simp only [position_lower, Fin.addCases_left]
    · simp only [position_upper, Fin.addCases_right]
  right_inv p := by
    induction p using Fin.addCases with
    | left a => simp only [Fin.addCases_left, position_lower]
    | right a => simp only [Fin.addCases_right, position_upper]

/-- The bijection `positionEquiv` is the position. -/
@[simp]
theorem coe_positionEquiv : ⇑positionEquiv = position :=
  rfl

/-- The two-layer monomial at the position `a` of the lower block is `(lower, a)`. -/
@[simp]
theorem positionEquiv_symm_castAdd (a : Fin 16) :
    positionEquiv.symm (Fin.castAdd 16 a) = (.lower, a) :=
  Fin.addCases_left (motive := fun _ => TwoLayerMonomial) a

/-- The two-layer monomial at the position `16 + a` of the upper block is `(upper, a)`. -/
@[simp]
theorem positionEquiv_symm_natAdd (a : Fin 16) :
    positionEquiv.symm (Fin.natAdd 16 a) = (.upper, a) :=
  Fin.addCases_right (motive := fun _ => TwoLayerMonomial) a

/-- Distinct two-layer monomials have distinct positions. -/
theorem position_injective : Function.Injective position :=
  positionEquiv.injective

/-- Every position of a stacked vector is the position of a two-layer monomial. -/
theorem position_surjective : Function.Surjective position :=
  positionEquiv.surjective

end TwoLayerMonomial

end Positions

section Families

/-- The common family `𝒜_c` of shear sets: the set `{0}` and the sets `T` of variables with
`0 ∉ T` and `|T| ≤ 2`; eight sets. -/
def commonShearFamily : Finset (Finset (Fin 4)) :=
  insert {0} (Finset.univ.filter fun T => 0 ∉ T ∧ T.card ≤ 2)

/-- A set lies in the common family iff it is `{0}`, or it avoids `0` and has at most two
elements. -/
theorem mem_commonShearFamily {T : Finset (Fin 4)} :
    T ∈ commonShearFamily ↔ T = {0} ∨ 0 ∉ T ∧ T.card ≤ 2 := by
  simp [commonShearFamily]

/-- The common family has eight sets. -/
theorem card_commonShearFamily : commonShearFamily.card = 8 := by
  decide +kernel

/-- The common family is closed under taking subsets. -/
theorem isLowerSet_commonShearFamily : IsLowerSet (commonShearFamily : Set (Finset (Fin 4))) := by
  intro U T h hU
  rw [Finset.mem_coe] at hU ⊢
  revert U T
  decide +kernel

/-- The quadratic family `𝒜_Q` of shear sets, for a two-element set `Q` of variables: the sets
with at most one element and the two-element sets other than `Q`; ten sets. -/
def quadraticShearFamily (Q : Finset (Fin 4)) : Finset (Finset (Fin 4)) :=
  Finset.univ.filter fun T => T.card ≤ 1 ∨ T.card = 2 ∧ T ≠ Q

/-- A set lies in the quadratic family of `Q` iff it has at most one element, or it has two
elements and differs from `Q`. -/
theorem mem_quadraticShearFamily {Q T : Finset (Fin 4)} :
    T ∈ quadraticShearFamily Q ↔ T.card ≤ 1 ∨ T.card = 2 ∧ T ≠ Q := by
  simp [quadraticShearFamily]

/-- The quadratic family of a two-element set has ten sets. -/
theorem card_quadraticShearFamily {Q : Finset (Fin 4)} (hQ : Q.card = 2) :
    (quadraticShearFamily Q).card = 10 := by
  revert Q
  decide +kernel

/-- Every quadratic family is closed under taking subsets. -/
theorem isLowerSet_quadraticShearFamily (Q : Finset (Fin 4)) :
    IsLowerSet (quadraticShearFamily Q : Set (Finset (Fin 4))) := by
  intro U T h hU
  rw [Finset.mem_coe, mem_quadraticShearFamily] at hU ⊢
  have hle := Finset.card_le_card h
  rcases hU with hU | ⟨hU, hUQ⟩
  · exact Or.inl (hle.trans hU)
  · rcases Nat.lt_or_ge T.card 2 with hT | hT
    · exact Or.inl (Nat.lt_succ_iff.mp hT)
    · have hTU : T = U := Finset.eq_of_subset_of_card_le h (by omega)
      exact Or.inr ⟨by omega, hTU ▸ hUQ⟩

end Families

section Raising

open TwoLayerMonomial

/-- The raising relation `m ⪰_𝒜 m'` for a family `𝒜` of shear sets: `m = (ℓ, a)` can be raised
to `m' = (ℓ', b)` when both are upper and `S(b) ⊆ S(a)`, when both are lower and `S(b) ⊆ S(a)`,
or when `m` is upper, `m'` is lower and `S(b) \ S(a) ∈ 𝒜`. A lower monomial can never be raised
to an upper one. -/
def RaisingRelation (A : Finset (Finset (Fin 4))) : TwoLayerMonomial → TwoLayerMonomial → Prop
  | (.upper, a), (.upper, b) => digitSet b ⊆ digitSet a
  | (.lower, a), (.lower, b) => digitSet b ⊆ digitSet a
  | (.upper, a), (.lower, b) => digitSet b \ digitSet a ∈ A
  | (.lower, _), (.upper, _) => False

/-- The raising relation is decidable. -/
instance RaisingRelation.instDecidableRel (A : Finset (Finset (Fin 4))) :
    DecidableRel (RaisingRelation A)
  | (.upper, a), (.upper, b) => inferInstanceAs (Decidable (digitSet b ⊆ digitSet a))
  | (.lower, a), (.lower, b) => inferInstanceAs (Decidable (digitSet b ⊆ digitSet a))
  | (.upper, a), (.lower, b) => inferInstanceAs (Decidable (digitSet b \ digitSet a ∈ A))
  | (.lower, _), (.upper, _) => inferInstanceAs (Decidable False)

variable {A : Finset (Finset (Fin 4))}

/-- Within the upper layer, `(upper, a) ⪰ (upper, b)` iff `S(b) ⊆ S(a)`. -/
@[simp]
theorem raisingRelation_upper_upper {a b : Fin 16} :
    RaisingRelation A (.upper, a) (.upper, b) ↔ digitSet b ⊆ digitSet a :=
  Iff.rfl

/-- Within the lower layer, `(lower, a) ⪰ (lower, b)` iff `S(b) ⊆ S(a)`. -/
@[simp]
theorem raisingRelation_lower_lower {a b : Fin 16} :
    RaisingRelation A (.lower, a) (.lower, b) ↔ digitSet b ⊆ digitSet a :=
  Iff.rfl

/-- Across the layers, `(upper, a) ⪰ (lower, b)` iff the shear set `S(b) \ S(a)` lies in `𝒜`. -/
@[simp]
theorem raisingRelation_upper_lower {a b : Fin 16} :
    RaisingRelation A (.upper, a) (.lower, b) ↔ digitSet b \ digitSet a ∈ A :=
  Iff.rfl

/-- A lower monomial can never be raised to an upper one. -/
@[simp]
theorem not_raisingRelation_lower_upper {a b : Fin 16} :
    ¬RaisingRelation A (.lower, a) (.upper, b) :=
  id

/-- The raising relation is reflexive: `m ⪰_𝒜 m`. -/
theorem raisingRelation_refl (A : Finset (Finset (Fin 4))) : ∀ m, RaisingRelation A m m
  | (.upper, _) => Finset.Subset.refl _
  | (.lower, _) => Finset.Subset.refl _

/-- An index whose digit set contains that of `b` is at least `b`, checked at every pair of
indices. -/
private theorem le_of_digitSet_subset : ∀ a b : Fin 16, digitSet b ⊆ digitSet a → b ≤ a := by
  decide +kernel

/-- Positions decrease along the raising relation: `m ⪰_𝒜 m'` implies `p(m') ≤ p(m)`. -/
theorem RaisingRelation.position_le :
    ∀ {m m' : TwoLayerMonomial}, RaisingRelation A m m' → position m' ≤ position m
  | (.upper, a), (.upper, b), h => by
    rw [Fin.le_def, val_position_upper, val_position_upper]
    exact Nat.add_le_add_left (Fin.le_def.mp (le_of_digitSet_subset a b h)) 16
  | (.lower, a), (.lower, b), h => by
    rw [Fin.le_def, val_position_lower, val_position_lower]
    exact Fin.le_def.mp (le_of_digitSet_subset a b h)
  | (.upper, a), (.lower, b), _ => (position_lower_lt_position_upper b a).le
  | (.lower, _), (.upper, _), h => h.elim

/-- The raising relation is antisymmetric: `m ⪰_𝒜 m'` and `m' ⪰_𝒜 m` imply `m = m'`. -/
theorem RaisingRelation.antisymm {m m' : TwoLayerMonomial} (h : RaisingRelation A m m')
    (h' : RaisingRelation A m' m) : m = m' :=
  position_injective (le_antisymm h'.position_le h.position_le)

/-- The oriented form of comparability: if `m` and `m'` are comparable and `p(m') ≤ p(m)`, then
`m ⪰_𝒜 m'`. -/
theorem raisingRelation_of_position_le {m m' : TwoLayerMonomial}
    (h : RaisingRelation A m m' ∨ RaisingRelation A m' m) (hp : position m' ≤ position m) :
    RaisingRelation A m m' := by
  rcases h with h | h
  · exact h
  · rw [position_injective (le_antisymm hp h.position_le)]
    exact raisingRelation_refl A m

end Raising

section Moves

/-- The difference index `b ⊖ a`: the index with digit set `S(b) \ S(a)`, obtained by clearing in
`b` the binary digits of `a`. -/
def digitSDiff (b a : Fin 16) : Fin 16 :=
  ⟨b.val &&& (15 ^^^ a.val), lt_of_le_of_lt Nat.and_le_left b.isLt⟩

/-- The digit set of `b ⊖ a` is `S(b) \ S(a)`. -/
@[simp]
theorem digitSet_digitSDiff (b a : Fin 16) :
    digitSet (digitSDiff b a) = digitSet b \ digitSet a := by
  revert b a
  decide +kernel

/-- A move on two-layer monomials: a deletion of a variable or a shear by an index. -/
inductive TwoLayerMove where
  /-- The deletion `d_i`, erasing the variable `i`. -/
  | deletion (i : Fin 4)
  /-- The shear `s_q`, moving an upper monomial to the lower layer and adding the variables of
  `q`. -/
  | shear (q : Fin 16)
  deriving DecidableEq

namespace TwoLayerMove

/-- The result of a move at a two-layer monomial for the family `𝒜` of shear sets, or `none` when
the move is illegal there. The deletion `d_i` is legal at `(ℓ, a)` when `i ∈ S(a)` and gives
`(ℓ, a \ i)`; the shear `s_q` is legal at `(ℓ, a)` when `ℓ` is upper, `S(q) ∈ 𝒜` and `S(q)` is
disjoint from `S(a)`, and gives `(lower, a ∪ q)`. -/
def result (A : Finset (Finset (Fin 4))) : TwoLayerMove → TwoLayerMonomial → Option TwoLayerMonomial
  | deletion i, (ℓ, a) => if i ∈ digitSet a then some (ℓ, digitErase a i) else none
  | shear q, (ℓ, a) =>
    if ℓ = .upper ∧ digitSet q ∈ A ∧ Disjoint (digitSet q) (digitSet a) then
      some (.lower, digitUnion a q)
    else none

variable {A : Finset (Finset (Fin 4))}

/-- The result of a deletion: `d_i` gives `(ℓ, a \ i)` if `i ∈ S(a)` and fails otherwise. -/
theorem result_deletion (i : Fin 4) (ℓ : Layer) (a : Fin 16) :
    (deletion i).result A (ℓ, a) = if i ∈ digitSet a then some (ℓ, digitErase a i) else none :=
  rfl

/-- The result of a shear: `s_q` gives `(lower, a ∪ q)` if `ℓ` is upper, `S(q) ∈ 𝒜` and `S(q)` is
disjoint from `S(a)`, and fails otherwise. -/
theorem result_shear (q : Fin 16) (ℓ : Layer) (a : Fin 16) :
    (shear q).result A (ℓ, a) =
      if ℓ = .upper ∧ digitSet q ∈ A ∧ Disjoint (digitSet q) (digitSet a) then
        some (.lower, digitUnion a q)
      else none :=
  rfl

/-- The result of running a word, a list of moves, from a two-layer monomial: the moves are
applied in order, and the run fails, with value `none`, as soon as one move is illegal. The empty
word succeeds with the monomial itself. -/
def runWord (A : Finset (Finset (Fin 4))) :
    List TwoLayerMove → TwoLayerMonomial → Option TwoLayerMonomial
  | [], m => some m
  | μ :: w, m => (μ.result A m).bind (runWord A w)

/-- Running the empty word succeeds with the monomial itself. -/
@[simp]
theorem runWord_nil (m : TwoLayerMonomial) : runWord A [] m = some m :=
  rfl

/-- Running a word `μ :: w` applies the move `μ`, then runs `w` from its result. -/
@[simp]
theorem runWord_cons (μ : TwoLayerMove) (w : List TwoLayerMove) (m : TwoLayerMonomial) :
    runWord A (μ :: w) m = (μ.result A m).bind (runWord A w) :=
  rfl

/-- Running `w ++ w'` runs `w`, then `w'` from its result. -/
theorem runWord_append (w w' : List TwoLayerMove) (m : TwoLayerMonomial) :
    runWord A (w ++ w') m = (runWord A w m).bind (runWord A w') := by
  induction w generalizing m with
  | nil => rfl
  | cons μ w ih =>
    rw [List.cons_append, runWord_cons, runWord_cons, Option.bind_assoc]
    exact congrArg _ (funext ih)

/-- The word realizing `m ⪰_𝒜 m'` for `m = (ℓ, a)` and `m' = (ℓ', b)`: the shear `s_{b ⊖ a}`
when `m` is upper and `m'` is lower, and no shear otherwise, followed by the deletions `d_j` for
the `j ∈ S(a) \ S(b)` in increasing order. -/
def raisingWord (m m' : TwoLayerMonomial) : List TwoLayerMove :=
  (if m.1 = .upper ∧ m'.1 = .lower then [shear (digitSDiff m'.2 m.2)] else []) ++
    ((List.finRange 4).filter fun j => j ∈ digitSet m.2 ∧ j ∉ digitSet m'.2).map deletion

/-- Deleting distinct variables of `S(a)` one at a time erases them from `a`. -/
private theorem runWord_map_deletion (ℓ : Layer) :
    ∀ (L : List (Fin 4)) (a : Fin 16), L.Nodup → (∀ j ∈ L, j ∈ digitSet a) →
      runWord A (L.map deletion) (ℓ, a) = some (ℓ, ofDigitSet (digitSet a \ L.toFinset))
  | [], a, _, _ => by
    rw [List.map_nil, runWord_nil, List.toFinset_nil, Finset.sdiff_empty, ofDigitSet_digitSet]
  | j :: L, a, hnd, hmem => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, runWord_cons, result_deletion, ite_eq_left (hmem j List.mem_cons_self),
      Option.bind_some, runWord_map_deletion ℓ L (digitErase a j) hnd.2 fun j' hj' => ?_]
    · congr 3
      ext x
      simp only [digitSet_digitErase, Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons,
        Finset.mem_insert, List.mem_toFinset]
      tauto
    · rw [digitSet_digitErase, Finset.mem_erase]
      exact ⟨fun h => hnd.1 (h ▸ hj'), hmem j' (List.mem_cons_of_mem j hj')⟩

/-- Deleting, in increasing order, the variables of `T \ U` for `T ⊆ S(a)` erases them from `a`. -/
private theorem runWord_map_deletion_filter (ℓ : Layer) {a : Fin 16} {T : Finset (Fin 4)}
    (U : Finset (Fin 4)) (hT : T ⊆ digitSet a) :
    runWord A (((List.finRange 4).filter fun j => j ∈ T ∧ j ∉ U).map deletion) (ℓ, a) =
      some (ℓ, ofDigitSet (digitSet a \ (T \ U))) := by
  have hL : ((List.finRange 4).filter fun j => j ∈ T ∧ j ∉ U).toFinset = T \ U := by
    ext j
    simp
  rw [runWord_map_deletion ℓ _ a ((List.nodup_finRange 4).filter _) fun j hj => ?_, hL]
  rw [List.mem_filter, decide_eq_true_iff] at hj
  exact hT hj.2.1

end TwoLayerMove

open TwoLayerMove

/-- Words realize the raising relation: if `m ⪰_𝒜 m'`, running `raisingWord m m'` from `m`
succeeds with result `m'`. -/
theorem RaisingRelation.runWord_raisingWord {A : Finset (Finset (Fin 4))} :
    ∀ {m m' : TwoLayerMonomial}, RaisingRelation A m m' → runWord A (raisingWord m m') m = some m'
  | (.upper, a), (.upper, b), h => by
    rw [raisingWord, ite_eq_right (by simp), List.nil_append,
      runWord_map_deletion_filter _ _ subset_rfl, Finset.sdiff_sdiff_eq_self h, ofDigitSet_digitSet]
  | (.lower, a), (.lower, b), h => by
    rw [raisingWord, ite_eq_right (by simp), List.nil_append,
      runWord_map_deletion_filter _ _ subset_rfl, Finset.sdiff_sdiff_eq_self h, ofDigitSet_digitSet]
  | (.upper, a), (.lower, b), h => by
    have hshear : (shear (digitSDiff b a)).result A (.upper, a) =
        some (.lower, digitUnion a (digitSDiff b a)) := by
      rw [result_shear, ite_eq_left ⟨rfl, by rwa [digitSet_digitSDiff], by
        rw [digitSet_digitSDiff]; exact Finset.sdiff_disjoint⟩]
    rw [raisingWord, ite_eq_left ⟨rfl, rfl⟩, List.singleton_append, runWord_cons, hshear,
      Option.bind_some, runWord_map_deletion_filter _ _ (by
        rw [digitSet_digitUnion]; exact Finset.subset_union_left)]
    congr 2
    apply digitSet_injective
    ext x
    simp only [digitSet_ofDigitSet, digitSet_digitUnion, digitSet_digitSDiff, Finset.mem_sdiff,
      Finset.mem_union]
    tauto
  | (.lower, _), (.upper, _), h => h.elim

end Moves

end Erdos1162.AlgebraicNormalForm
