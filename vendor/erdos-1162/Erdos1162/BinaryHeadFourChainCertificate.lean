module

public import Erdos1162.RankedChainPartitions

/-! Ordered leading-label chains from four incomparable shear supports. -/

set_option autoImplicit false

public section

namespace Erdos1162.BinaryHeadFourChainCertificate

open AlgebraicNormalForm
open AlgebraicNormalForm
open BinaryHeadThreeTopPaths (HeadRaises)

/-- A derivative, the extra top shear, or one of the available kernel shears. -/
inductive Op (n : ℕ) where
  | derivative (i : Fin 4)
  | extra
  | shear (k : Fin n)
  deriving DecidableEq

/-- The run of a word `w = (o₁, …, oₘ)` of operations from a state `x` under a partial step map
`s`: the empty word runs from `x` to `x`, and `o₁ :: w'` runs from `x` to the run of `w'` from
`s o₁ x` when `s o₁ x` is a state, and fails when `s o₁ x` fails. -/
@[expose] def runSteps {O A : Type*} (s : O → A → Option A) : List O → A → Option A
  | [], x => some x
  | o :: w, x => (s o x).bind (runSteps s w)

/-- The empty word runs from `x` to `x`. -/
@[simp] theorem runSteps_nil {O A : Type*} (s : O → A → Option A) (x : A) :
    runSteps s [] x = some x := rfl

/-- The word `o :: w` runs from `x` to the run of `w` from `s o x`, and fails when `s o x`
fails. -/
@[simp] theorem runSteps_cons {O A : Type*} (s : O → A → Option A) (o : O) (w : List O)
    (x : A) : runSteps s (o :: w) x = (s o x).bind (runSteps s w) := rfl

variable {n : ℕ}

/-- The step for the shear labels `c_0, …, c_{n-1}` on two-layer monomials, a partial map: at
`(ℓ, a)` the derivative `d_i` is legal when `i ∈ S(a)` and gives `(ℓ, a \ i)`, the extra move is
legal when `0 ∈ S(a)` and `3 ∉ S(a)` and gives `(ℓ, t(a))`, and the shear `s_k` is legal when `ℓ`
is upper and `S(c_k) ∩ S(a) = ∅` and gives `(lower, c_k ∪ a)`. An illegal operation gives
`none`. -/
@[expose] def shearLabelStep (shears : Fin n → Fin 16) :
    Op n → TwoLayerMonomial → Option TwoLayerMonomial
  | .derivative i, (ℓ, a) => if i ∈ digitSet a then some (ℓ, digitErase a i) else none
  | .extra, (ℓ, a) => if 0 ∈ digitSet a ∧ 3 ∉ digitSet a then some (ℓ, shearTarget a) else none
  | .shear k, (ℓ, a) =>
    if ℓ = .upper ∧ Disjoint (digitSet (shears k)) (digitSet a) then
      some (.lower, digitUnion (shears k) a)
    else none

/-- The step of a derivative: `d_i` gives `(ℓ, a \ i)` if `i ∈ S(a)` and fails otherwise. -/
theorem shearLabelStep_derivative (shears : Fin n → Fin 16) (i : Fin 4) (ℓ : Layer) (a : Fin 16) :
    shearLabelStep shears (.derivative i) (ℓ, a) =
      if i ∈ digitSet a then some (ℓ, digitErase a i) else none :=
  rfl

/-- The step of the extra move: it gives `(ℓ, t(a))` if `0 ∈ S(a)` and `3 ∉ S(a)` and fails
otherwise. -/
theorem shearLabelStep_extra (shears : Fin n → Fin 16) (ℓ : Layer) (a : Fin 16) :
    shearLabelStep shears .extra (ℓ, a) =
      if 0 ∈ digitSet a ∧ 3 ∉ digitSet a then some (ℓ, shearTarget a) else none :=
  rfl

/-- The step of a shear: `s_k` gives `(lower, c_k ∪ a)` if `ℓ` is upper and
`S(c_k) ∩ S(a) = ∅`, and fails otherwise. -/
theorem shearLabelStep_shear (shears : Fin n → Fin 16) (k : Fin n) (ℓ : Layer) (a : Fin 16) :
    shearLabelStep shears (.shear k) (ℓ, a) =
      if ℓ = .upper ∧ Disjoint (digitSet (shears k)) (digitSet a) then
        some (.lower, digitUnion (shears k) a)
      else none :=
  rfl

@[expose] def step (shears : Fin n → Fin 16) (op : Op n) (a : Fin 32) : Option (Fin 32) :=
  (shearLabelStep shears op (TwoLayerMonomial.positionEquiv.symm a)).map TwoLayerMonomial.positionEquiv

theorem step_index (shears : Fin n → Fin 16) (op : Op n) (a : TwoLayerMonomial) :
    step shears op (TwoLayerMonomial.positionEquiv a) = (shearLabelStep shears op a).map TwoLayerMonomial.positionEquiv := by
  rw [step,Equiv.symm_apply_apply]

theorem runSteps_append {A : Type} (step : Op n → A → Option A) (p q : List (Op n)) (a : A) :
    runSteps step (p ++ q) a = (runSteps step p a).bind (runSteps step q) := by
  induction p generalizing a with
  | nil => rfl
  | cons op p ih => cases h : step op a <;> simp [runSteps,h,ih]

@[expose] def labels : Fin 6 → Fin 4 → Fin 16 :=
  ![![1, 6, 10, 12], ![3, 5, 6, 9], ![3, 5, 9, 14], ![3, 6, 9, 12], ![5, 6, 9, 10], ![6, 9, 10, 12]]

private def chainRows : Fin 6 → Fin 6 → List (Fin 32 × List (Op 4)) :=
  ![![[(22, [.derivative 1]), (20, [.shear 0]), (5, [.extra]), (12, [])],
      [(23, [.derivative 2]), (19, [.extra]), (26, [.derivative 3]), (18, [.derivative 1]), (16, [])],
      [(27, [.derivative 1]), (25, [.derivative 3]), (17, [.extra]), (24, [])],
      [(29, [.derivative 3]), (21, [.extra]), (28, [.shear 0]), (13, [.derivative 2]), (9, [.derivative 3]), (1, [.extra]), (8, [])],
      [(30, [.shear 0]), (15, [.derivative 2]), (11, [.derivative 3]), (3, [.extra]), (10, [.derivative 3]), (2, [.derivative 1]), (0, [])],
      [(31, [.derivative 0, .derivative 3, .shear 0]), (7, [.extra]), (14, [.derivative 3]), (6, [.derivative 1]), (4, [])]],
    ![[(23, [.extra]), (30, [.derivative 3]), (22, [.derivative 1]), (20, [.shear 3]), (13, [.derivative 3]), (5, [.extra]), (12, [])],
      [(27, [.derivative 1]), (25, [.derivative 3]), (17, [.extra]), (24, [.shear 0]), (11, [.derivative 1]), (9, [.derivative 3]), (1, [.extra]), (8, [])],
      [(29, [.derivative 3]), (21, [.extra]), (28, [.shear 0]), (15, [.derivative 3]), (7, [.extra]), (14, [.derivative 3]), (6, [.derivative 1]), (4, [])],
      [(31, [.derivative 2, .derivative 3]), (19, [.extra]), (26, [.derivative 3]), (18, [.derivative 1]), (16, [.shear 0]), (3, [.extra]), (10, [.derivative 3]), (2, [.derivative 1]), (0, [])],
      [],
      []],
    ![[(23, [.extra]), (30, [.derivative 3]), (22, [.derivative 1]), (20, [.shear 2]), (13, [.derivative 3]), (5, [.extra]), (12, [])],
      [(27, [.derivative 1]), (25, [.derivative 3]), (17, [.extra]), (24, [.shear 0]), (11, [.derivative 1]), (9, [.derivative 3]), (1, [.extra]), (8, [])],
      [(29, [.derivative 3]), (21, [.extra]), (28, [.shear 0]), (15, [.derivative 3]), (7, [.extra]), (14, [.derivative 3]), (6, [.derivative 1]), (4, [])],
      [(31, [.derivative 2, .derivative 3]), (19, [.extra]), (26, [.derivative 3]), (18, [.derivative 1]), (16, [.shear 0]), (3, [.extra]), (10, [.derivative 3]), (2, [.derivative 1]), (0, [])],
      [],
      []],
    ![[(23, [.extra]), (30, [.derivative 3]), (22, [.derivative 1]), (20, [.shear 2]), (13, [.derivative 3]), (5, [.extra]), (12, [])],
      [(27, [.derivative 1]), (25, [.derivative 3]), (17, [.extra]), (24, [.shear 0]), (11, [.derivative 1]), (9, [.derivative 3]), (1, [.extra]), (8, [])],
      [(29, [.derivative 3]), (21, [.extra]), (28, [.shear 0]), (15, [.derivative 3]), (7, [.extra]), (14, [.derivative 3]), (6, [.derivative 1]), (4, [])],
      [(31, [.derivative 2, .derivative 3]), (19, [.extra]), (26, [.derivative 3]), (18, [.derivative 1]), (16, [.shear 0]), (3, [.extra]), (10, [.derivative 3]), (2, [.derivative 1]), (0, [])],
      [],
      []],
    ![[(23, [.extra]), (30, [.derivative 3]), (22, [.shear 2]), (15, [.derivative 2]), (11, [.derivative 3]), (3, [.extra]), (10, [.derivative 3]), (2, [.derivative 1]), (0, [])],
      [(27, [.derivative 1]), (25, [.derivative 3]), (17, [.extra]), (24, [.shear 0]), (13, [.derivative 2]), (9, [.derivative 3]), (1, [.extra]), (8, [])],
      [(29, [.derivative 3]), (21, [.extra]), (28, [.derivative 3]), (20, [.derivative 2]), (16, [.shear 0]), (5, [.extra]), (12, [])],
      [(31, [.derivative 2, .derivative 3]), (19, [.extra]), (26, [.derivative 3]), (18, [.shear 0]), (7, [.extra]), (14, [.derivative 3]), (6, [.derivative 1]), (4, [])],
      [],
      []],
    ![[(23, [.extra]), (30, [.derivative 3]), (22, [.shear 1]), (15, [.derivative 3]), (7, [.extra]), (14, [.derivative 3]), (6, [.derivative 1]), (4, [])],
      [(27, [.derivative 1]), (25, [.derivative 3]), (17, [.extra]), (24, [.derivative 3]), (16, [.shear 1]), (9, [.derivative 3]), (1, [.extra]), (8, [])],
      [(29, [.derivative 3]), (21, [.extra]), (28, [.derivative 3]), (20, [.shear 1]), (13, [.derivative 3]), (5, [.extra]), (12, [])],
      [(31, [.derivative 2, .derivative 3]), (19, [.extra]), (26, [.derivative 3]), (18, [.shear 1]), (11, [.derivative 3]), (3, [.extra]), (10, [.derivative 3]), (2, [.derivative 1]), (0, [])],
      [],
      []]]

private def chainLabels (c : Fin 6) (j : Fin 6) : List (Fin 32) :=
  (chainRows c j).map Prod.fst

private def checked (c : Fin 6) : List (Fin 32 × List (Op 4)) → Bool
  | [] | [_] => true
  | a :: b :: rest => decide (runSteps (step (labels c)) a.2 a.1 = some b.1) && checked c (b :: rest)

set_option maxRecDepth 10000 in
private theorem certificate_checked : ∀ c : Fin 6,
    (∀ j : Fin 6, checked c (chainRows c j) = true) ∧
    (∀ a : Fin 32, ∃ j : Fin 6, a ∈ chainLabels c j) := by
  decide +kernel

private theorem extended_triple_coverage : ∀ (p : Fin 36) (d : Fin 16),
    (∀ k : Fin 3, d ≠ AlgebraicNormalForm.unrelatedTriple p k ∧
      ¬HeadRaises d (AlgebraicNormalForm.unrelatedTriple p k) ∧
      ¬HeadRaises (AlgebraicNormalForm.unrelatedTriple p k) d) →
    ∃ c : Fin 6, ∀ k : Fin 4, labels c k = d ∨
      ∃ j : Fin 3, labels c k = AlgebraicNormalForm.unrelatedTriple p j := by
  decide +kernel

/-- Four or more incomparable labels supply one of the six four-shear rows. -/
theorem antichain_contains_labels (s : Finset (Fin 16))
    (hs : IsAntichain HeadRaises (s : Set (Fin 16))) (hcard : 4 ≤ s.card) :
    ∃ c : Fin 6, ∀ k : Fin 4, labels c k ∈ s := by
  obtain ⟨p,hp⟩ := exists_unrelatedTriple_mem (Y := s) (by omega) hs
  let chosen := AlgebraicNormalForm.unrelatedTriple p
  let t := Finset.univ.image chosen
  have ht : t.card ≤ 3 := by
    have h : t.card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_image_le
    simpa only [Finset.card_univ,Fintype.card_fin] using h
  have hsub : ¬s ⊆ t := by
    intro h
    have hc := Finset.card_le_card h
    omega
  obtain ⟨d,hd,hdt⟩ := Finset.not_subset.mp hsub
  have hne (j : Fin 3) : d ≠ chosen j := fun he =>
    hdt (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,he.symm⟩)
  obtain ⟨c,hc⟩ := extended_triple_coverage p d (fun j =>
    ⟨hne j,hs hd (hp j) (hne j),hs (hp j) hd (hne j).symm⟩)
  refine ⟨c,fun k => ?_⟩
  rcases hc k with he | ⟨j,he⟩
  · exact he.symm ▸ hd
  · exact he.symm ▸ hp j

private def Reach (c : Fin 6) (a b : Fin 32) : Prop :=
  ∃ ops : List (Op 4), runSteps (step (labels c)) ops a = some b

private theorem reach_trans (c : Fin 6) {a b d : Fin 32} (hab : Reach c a b) (hbd : Reach c b d) :
    Reach c a d := by
  obtain ⟨p,hp⟩ := hab
  obtain ⟨q,hq⟩ := hbd
  exact ⟨p ++ q,by rw [runSteps_append,hp,Option.bind_some,hq]⟩

private theorem pairwise_of_checked (c : Fin 6) (l : List (Fin 32 × List (Op 4)))
    (h : checked c l = true) : (l.map Prod.fst).Pairwise (Reach c) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b rest =>
      have hc : (decide (runSteps (step (labels c)) a.2 a.1 = some b.1) && checked c (b :: rest)) = true := h
      obtain ⟨hstep,hrest⟩ := Bool.and_eq_true_iff.mp hc
      have hab : Reach c a.1 b.1 := ⟨a.2,of_decide_eq_true hstep⟩
      have htail := ih hrest
      change (a.1 :: (b :: rest).map Prod.fst).Pairwise (Reach c)
      apply List.pairwise_cons.mpr
      refine ⟨?_,htail⟩
      intro d hd
      change d ∈ b.1 :: rest.map Prod.fst at hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hab
      · exact reach_trans c hab ((List.pairwise_cons.mp htail).1 _ hd)

/-- The chain selected for each of the 32 leading labels. -/
noncomputable def colour (c : Fin 6) (a : Fin 32) : Fin 6 :=
  ((certificate_checked c).2 a).choose

/-- The position along the selected chain, independent of the polynomial
coordinate order used to define leading terms. -/
noncomputable def rank (c : Fin 6) (a : Fin 32) : ℕ :=
  (chainLabels c (colour c a)).idxOf a

private theorem colour_mem (c : Fin 6) (a : Fin 32) : a ∈ chainLabels c (colour c a) :=
  ((certificate_checked c).2 a).choose_spec

/-- Each certificate supplies an operator word from an earlier label to a
later label in the same chain, in the original polynomial coordinates. -/
theorem exists_pair_path_of_same_colour_rank_le (c : Fin 6) (a b : Fin 32)
    (hcolour : colour c a = colour c b) (hrank : rank c a ≤ rank c b) :
    ∃ ops : List (Op 4), runSteps (step (labels c)) ops a = some b := by
  let l := chainLabels c (colour c a)
  have ha : a ∈ l := colour_mem c a
  have hb : b ∈ l := by
    change b ∈ chainLabels c (colour c a)
    rw [hcolour]
    exact colour_mem c b
  have hia : l.idxOf a < l.length := List.idxOf_lt_length_of_mem ha
  have hib : l.idxOf b < l.length := List.idxOf_lt_length_of_mem hb
  have hgetA : l[l.idxOf a] = a := List.getElem_idxOf hia
  have hgetB : l[l.idxOf b] = b := List.getElem_idxOf hib
  have hle : l.idxOf a ≤ l.idxOf b := by
    simpa only [rank,l,hcolour] using hrank
  rcases lt_or_eq_of_le hle with hlt | he
  · have hp : l.Pairwise (Reach c) :=
      pairwise_of_checked c _ ((certificate_checked c).1 (colour c a))
    have h := (List.pairwise_iff_getElem.mp hp) _ _ hia hib hlt
    rwa [hgetA,hgetB] at h
  · have hab : a = b := hgetA.symm.trans (by simpa only [he] using hgetB)
    subst b
    exact ⟨[],rfl⟩

/-- info: 'Erdos1162.BinaryHeadFourChainCertificate.antichain_contains_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms antichain_contains_labels

/-- info: 'Erdos1162.BinaryHeadFourChainCertificate.exists_pair_path_of_same_colour_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_pair_path_of_same_colour_rank_le

end Erdos1162.BinaryHeadFourChainCertificate
