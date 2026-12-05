module

public import Erdos1162.AntichainMiddleLevel
public import Erdos1162.CoinvariantLeadingCoordinates
public import Erdos1162.OrderedTransversal
public import Mathlib.RepresentationTheory.Coinduced
import Mathlib.Tactic.Group

/-!
# Coinvariants of representations inside coinduced representations

Let `H` have index `p ^ t` in a finite `p`-group `G`, and let `σ` be a representation of `H` on a
finite-dimensional space `V` with basis `e`. An ordered transversal `T` of `H` in `G` gives
coordinates on the coinduced representation `Coind_H^G V`, the functions `f : G → V` with
`f (h * y) = σ h (f y)`: the transversal coordinates of `f` are the coordinates `e.repr (f (T b)) j`
at the positions `(b, j)`, ordered first by the word `b` in the positional order and then by `j`.

They are injective, since `f` is determined by its values on a transversal, and they raise leading
coordinates: if `f` has leading coordinate `(b, j)` and `b ≤ c` digitwise, then
`T(c)⁻¹ * T(b)` moves `f` to a function with leading coordinate `(c, j)`
(`IsLeadingCoordinate.coind_inv_mul`). The relation "same `j`, digitwise smaller word" on positions
therefore has the raising property, and the coinvariants of a representation `U` embedded in the
coinduced representation have a basis whose leading coordinates are pairwise unrelated. For each
`j` the words of these positions form an antichain of the grid `[p]^t`, so there are at most
`M(p, t)` of them, which gives `dim U_G ≤ dim V * M(p, t)`
(`finrank_coinvariants_le_mul_middleLevelNumber`).
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V] {H : Subgroup G}
  {κ : Type*} {p t : ℕ}

/-- The transversal coordinates of the coinduced representation along the family `T` of words: the
entry of `f` at the position `(b, j)` is the `j`-th coordinate of `f (T b)` in the basis `e`. The
positions are ordered first by the word `b` in the positional order, then by `j`. -/
noncomputable def transversalCoordinates (σ : Representation k H V) (e : Module.Basis κ k V)
    (T : Grid p t → G) :
    Representation.coindV H.subtype σ →ₗ[k] (Colex (Grid p t) ×ₗ κ → k) where
  toFun f q := e.repr (f.1 (T (ofColex (ofLex q).1))) (ofLex q).2
  map_add' f g := by
    ext q
    simp
  map_smul' c f := by
    ext q
    simp

/-- The entry of the transversal coordinates of `f` at the position `(b, j)` is the `j`-th
coordinate of `f (T b)`. -/
@[simp]
theorem transversalCoordinates_apply (σ : Representation k H V) (e : Module.Basis κ k V)
    (T : Grid p t → G) (f : Representation.coindV H.subtype σ) (b : Grid p t) (j : κ) :
    transversalCoordinates σ e T f (toLex (toColex b, j)) = e.repr (f.1 (T b)) j :=
  rfl

variable [Fact p.Prime] {K : Fin (t + 1) → Subgroup G} {x : Fin t → G}

/-- **Transversal coordinates are injective.** For an ordered transversal of `H` in `G`, a function
of the coinduced representation is determined by its transversal coordinates. -/
theorem transversalCoordinates_injective (hK : IsIndexChain p H ⊤ K)
    (hxK : ∀ i, x i ∈ K i.succ) (hxK' : ∀ i, x i ∉ K i.castSucc) (σ : Representation k H V)
    (e : Module.Basis κ k V) :
    Function.Injective (transversalCoordinates σ e (orderedTransversal (p := p) x)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  have hT (b : Grid p t) : f.1 (orderedTransversal x b) = 0 :=
    e.ext_elem fun j => by simpa using congrFun hf (toLex (toColex b, j))
  refine Subtype.ext (funext fun y => ?_)
  obtain ⟨h, hh, b, rfl⟩ := exists_mul_orderedTransversal_eq hK hxK hxK' (Subgroup.mem_top y)
  have hf := (Representation.mem_coindV _ _ _).mp f.2 ⟨h, hh⟩ (orderedTransversal x b)
  rw [Subgroup.coe_subtype] at hf
  rw [hf, hT, map_zero]
  rfl

/-- **Raising leading coordinates.** Let `f` in the coinduced representation have leading
coordinate `(b, j)` under the transversal coordinates, and let `b ≤ c` digitwise. Then
`T(c)⁻¹ * T(b)` moves `f` to a function with leading coordinate `(c, j)`. -/
theorem IsLeadingCoordinate.coind_inv_mul [LinearOrder κ] (hK : IsIndexChain p H ⊤ K)
    (hxK : ∀ i, x i ∈ K i.succ) (hxK' : ∀ i, x i ∉ K i.castSucc) {σ : Representation k H V}
    {e : Module.Basis κ k V} {f : Representation.coindV H.subtype σ} {b c : Grid p t} {j : κ}
    (hf : IsLeadingCoordinate (transversalCoordinates σ e (orderedTransversal x)) f
      (toLex (toColex b, j)))
    (hbc : b ≤ c) :
    IsLeadingCoordinate (transversalCoordinates σ e (orderedTransversal x))
      (Representation.coind H.subtype σ ((orderedTransversal x c)⁻¹ * orderedTransversal x b) f)
      (toLex (toColex c, j)) := by
  have hg (y : G) : (Representation.coind H.subtype σ
      ((orderedTransversal x c)⁻¹ * orderedTransversal x b) f).1 y =
      f.1 (y * ((orderedTransversal x c)⁻¹ * orderedTransversal x b)) :=
    rfl
  have hgc : (Representation.coind H.subtype σ
      ((orderedTransversal x c)⁻¹ * orderedTransversal x b) f).1 (orderedTransversal x c) =
      f.1 (orderedTransversal x b) := by
    rw [hg, mul_inv_cancel_left]
  -- `f` vanishes at the transversal elements of the words after `b`.
  have hzero {d : Grid p t} (hbd : toColex b < toColex d) : f.1 (orderedTransversal x d) = 0 :=
    e.ext_elem fun j' => by
      simpa using hf.apply_eq_zero_of_lt (c := toLex (toColex d, j'))
        (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hbd))
  rw [isLeadingCoordinate_iff]
  refine ⟨?_, fun q hq => ?_⟩
  · rw [transversalCoordinates_apply, hgc]
    exact hf.apply_ne_zero
  obtain ⟨d, j', rfl⟩ : ∃ (d : Grid p t) (j' : κ), toLex (toColex d, j') = q :=
    ⟨ofColex (ofLex q).1, (ofLex q).2, rfl⟩
  rw [transversalCoordinates_apply]
  rcases Prod.Lex.toLex_lt_toLex.mp hq with hcd | ⟨hcd, hjj'⟩
  · -- A word `d` after `c`: `T(d) * T(c)⁻¹ * T(b)` lies in a coset `H T(d')` with `d'` after `b`.
    obtain ⟨h, hh, d', hd'⟩ := exists_mul_orderedTransversal_eq hK hxK hxK'
      (Subgroup.mem_top (orderedTransversal x d *
        ((orderedTransversal x c)⁻¹ * orderedTransversal x b)))
    have hval : (Representation.coind H.subtype σ
        ((orderedTransversal x c)⁻¹ * orderedTransversal x b) f).1 (orderedTransversal x d) =
        σ ⟨h, hh⟩ (f.1 (orderedTransversal x d')) := by
      rw [hg, ← hd']
      exact (Representation.mem_coindV _ _ _).mp f.2 ⟨h, hh⟩ (orderedTransversal x d')
    rcases lt_trichotomy (toColex d') (toColex b) with hd'b | hd'b | hd'b
    · -- `d'` before `b`: then `d` would come before `c`.
      obtain ⟨h', hh', e', he'c, he'⟩ :=
        exists_orderedTransversal_mul_inv_mul_eq hK hxK hxK' hd'b hbc
      have hde' : orderedTransversal x d * (orderedTransversal x e')⁻¹ ∈ H := by
        have hd : orderedTransversal x d = h * h' * orderedTransversal x e' := by
          calc orderedTransversal x d = h * orderedTransversal x d' *
                (orderedTransversal x b)⁻¹ * orderedTransversal x c := by
                rw [hd']
                group
            _ = h * (orderedTransversal x d' * (orderedTransversal x b)⁻¹ *
                orderedTransversal x c) := by
                group
            _ = h * h' * orderedTransversal x e' := by
                rw [he', mul_assoc]
        rw [hd, mul_inv_cancel_right]
        exact mul_mem hh hh'
      rw [eq_of_orderedTransversal_mul_inv_mem hK hxK hxK' hde'] at hcd
      exact absurd (hcd.trans he'c) (lt_irrefl _)
    · -- `d' = b`: then `d = c`.
      rw [toColex_inj] at hd'b
      subst hd'b
      have hdc : orderedTransversal x d * (orderedTransversal x c)⁻¹ ∈ H := by
        have hd : orderedTransversal x d * (orderedTransversal x c)⁻¹ = h := by
          calc orderedTransversal x d * (orderedTransversal x c)⁻¹ =
                orderedTransversal x d * ((orderedTransversal x c)⁻¹ * orderedTransversal x d') *
                  (orderedTransversal x d')⁻¹ := by
                group
            _ = h := by
                rw [← hd', mul_inv_cancel_right]
        rw [hd]
        exact hh
      rw [eq_of_orderedTransversal_mul_inv_mem hK hxK hxK' hdc] at hcd
      exact absurd hcd (lt_irrefl _)
    · -- `d'` after `b`: `f` vanishes there.
      rw [hval, hzero hd'b, map_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  · -- The word `c` itself, at a later basis index: the entry is that of `f` at `(b, j')`.
    rw [toColex_inj] at hcd
    subst hcd
    rw [hgc]
    exact hf.apply_eq_zero_of_lt (c := toLex (toColex b, j'))
      (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hjj'⟩))

/-- **Coinvariants inside a coinduced representation.** Let `H` have index `p ^ t` in a finite
`p`-group `G`, let `σ` be a representation of `H` on a finite-dimensional space `V`, and let `π` be
a representation of `G` that embeds in the coinduced representation `Coind_H^G V` by an injective
intertwining map. Then the coinvariants of `π` have dimension at most `dim V * M(p, t)`. -/
theorem finrank_coinvariants_le_mul_middleLevelNumber [Finite G] (hG : IsPGroup p G)
    (ht : H.index = p ^ t) (σ : Representation k H V) [FiniteDimensional k V] {U : Type*}
    [AddCommGroup U] [Module k U] (π : Representation k G U)
    (ψ : π.IntertwiningMap (Representation.coind H.subtype σ)) (hψ : Function.Injective ψ) :
    Module.finrank k π.Coinvariants ≤ Module.finrank k V * Grid.middleLevelNumber p t := by
  classical
  have hp : p.Prime := Fact.out
  -- An ordered transversal of `H` in `G`, of length `t`.
  obtain ⟨s, K, hK⟩ := IsPGroup.exists_isIndexChain hG (le_top : H ≤ ⊤)
  obtain rfl : s = t :=
    hK.length_eq hp.two_le (by rw [Subgroup.relIndex_top_right, ht])
  have hstep (i : Fin s) : ∃ y, y ∈ K i.succ ∧ y ∉ K i.castSucc := by
    by_contra! hno
    have hrel := (hK.isIndexStep i).relIndex_eq
    rw [Subgroup.relIndex_eq_one.mpr hno] at hrel
    exact hp.one_lt.ne hrel
  choose x hxK hxK' using hstep
  -- Injective coordinates on `U`, and the relation "same basis index, digitwise smaller word".
  let e := Module.finBasis k V
  let C := transversalCoordinates σ e (orderedTransversal (p := p) x) ∘ₗ ψ.toLinearMap
  have hC : Function.Injective C :=
    (transversalCoordinates_injective hK hxK hxK' σ e).comp hψ
  let R : Colex (Grid p s) ×ₗ Fin (Module.finrank k V) →
      Colex (Grid p s) ×ₗ Fin (Module.finrank k V) → Prop :=
    fun q q' => (ofLex q).2 = (ofLex q').2 ∧ ofColex (ofLex q).1 ≤ ofColex (ofLex q').1
  have hR (u : U) (q q' : Colex (Grid p s) ×ₗ Fin (Module.finrank k V))
      (hu : IsLeadingCoordinate C u q) (hqq' : R q q') :
      ∃ g : G, IsLeadingCoordinate C (π g u) q' := by
    obtain ⟨b, j, rfl⟩ : ∃ (b : Grid p s) (j : Fin (Module.finrank k V)),
        toLex (toColex b, j) = q :=
      ⟨ofColex (ofLex q).1, (ofLex q).2, rfl⟩
    obtain ⟨c, j', rfl⟩ : ∃ (c : Grid p s) (j' : Fin (Module.finrank k V)),
        toLex (toColex c, j') = q' :=
      ⟨ofColex (ofLex q').1, (ofLex q').2, rfl⟩
    obtain ⟨hj, hbc⟩ := hqq'
    change j = j' at hj
    subst hj
    refine ⟨(orderedTransversal x c)⁻¹ * orderedTransversal x b, ?_⟩
    have h := IsLeadingCoordinate.coind_inv_mul hK hxK hxK' (σ := σ) (e := e) (f := ψ u) (b := b)
      (c := c) (j := j) hu hbc
    change IsLeadingCoordinate (transversalCoordinates σ e (orderedTransversal (p := p) x))
      (ψ (π _ u)) _
    rwa [ψ.isIntertwining]
  let : Fintype (Colex (Grid p s)) := inferInstanceAs (Fintype (Grid p s))
  obtain ⟨-, -, a, -, -, ha, hanti⟩ :=
    exists_coinvariants_basis_isLeadingCoordinate_of_refl π hC (fun q => ⟨rfl, le_rfl⟩) hR
  -- Count the leading positions by their basis index.
  let S := Finset.univ.image a
  have hS : S.card = Module.finrank k π.Coinvariants := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]
  rw [← hS, Finset.card_eq_sum_card_fiberwise (f := fun q => (ofLex q).2) (t := Finset.univ)
    fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)]
  calc ∑ j : Fin (Module.finrank k V), (S.filter fun q => (ofLex q).2 = j).card
      ≤ ∑ _j : Fin (Module.finrank k V), Grid.middleLevelNumber p s :=
        Finset.sum_le_sum fun j _ => ?_
    _ = Module.finrank k V * Grid.middleLevelNumber p s := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  -- For a fixed basis index the words of the leading positions form an antichain.
  have hinj : Set.InjOn (fun q => ofColex (ofLex q).1)
      (S.filter fun q => (ofLex q).2 = j : Set (Colex (Grid p s) ×ₗ Fin (Module.finrank k V))) := by
    intro q hq q' hq' hqq'
    rw [Finset.coe_filter, Set.mem_ofPred_eq] at hq hq'
    exact congrArg toLex (Prod.ext (toColex_inj.mpr hqq') (hq.2.trans hq'.2.symm))
  rw [← Finset.card_image_of_injOn hinj]
  refine Grid.card_le_middleLevelNumber hp.one_lt.le ?_
  rintro _ hw _ hw' hne hle
  simp only [Finset.coe_image, Set.mem_image, Finset.coe_filter, Set.mem_ofPred_eq] at hw hw'
  obtain ⟨q, ⟨hqS, hqj⟩, rfl⟩ := hw
  obtain ⟨q', ⟨hq'S, hq'j⟩, rfl⟩ := hw'
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hqS
  obtain ⟨i', -, rfl⟩ := Finset.mem_image.mp hq'S
  exact hanti (Set.mem_range_self i) (Set.mem_range_self i') (fun h => hne (by rw [h]))
    ⟨hqj.trans hq'j.symm, hle⟩

end Erdos1162
