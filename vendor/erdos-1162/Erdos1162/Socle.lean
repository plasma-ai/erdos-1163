module

public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Minimal normal subgroups and the socle

A minimal normal subgroup of a group `G` is a nontrivial normal subgroup containing no normal
subgroup of `G` other than `1` and itself, that is, an atom of the lattice of normal subgroups.
The socle `Soc(G) = socle G` is the join of all minimal normal subgroups; it is a characteristic,
hence normal, subgroup, and it is `1` when `G` has no minimal normal subgroup.

In a finite group every nontrivial normal subgroup contains a minimal normal subgroup, so the
socle of a finite nontrivial group is nontrivial. A surjective homomorphism `f : G → H` maps a
minimal normal subgroup to `1` or to a minimal normal subgroup, so `f(Soc G) ≤ Soc H`; an
isomorphism maps the socle onto the socle, and for `N ⊴ G` the socle of the group `N` is normal
in `G`.
-/

@[expose] public section

namespace Erdos1162

variable {G H : Type*} [Group G] [Group H]

/-- A minimal normal subgroup `M` of `G`: `M ⊴ G`, `M ≠ 1`, and every normal subgroup `L` of `G`
with `1 ≠ L ≤ M` is `M`. -/
structure IsMinimalNormal (M : Subgroup G) : Prop where
  /-- A minimal normal subgroup is normal. -/
  normal : M.Normal
  /-- A minimal normal subgroup is nontrivial. -/
  ne_bot : M ≠ ⊥
  /-- Every nontrivial normal subgroup contained in a minimal normal subgroup `M` is `M`. -/
  eq_of_le : ∀ ⦃L : Subgroup G⦄, L.Normal → L ≠ ⊥ → L ≤ M → L = M

variable (G) in
/-- The socle `Soc(G)`: the join of all minimal normal subgroups of `G`. -/
def socle : Subgroup G :=
  sSup {M : Subgroup G | IsMinimalNormal M}

/-- Every minimal normal subgroup lies in the socle. -/
theorem IsMinimalNormal.le_socle {M : Subgroup G} (hM : IsMinimalNormal M) : M ≤ socle G :=
  le_sSup hM

/-- The socle lies in every subgroup containing all minimal normal subgroups. -/
theorem socle_le {X : Subgroup G} (h : ∀ M : Subgroup G, IsMinimalNormal M → M ≤ X) :
    socle G ≤ X :=
  sSup_le h

/-- If `f : G → H` is surjective and `M` is a minimal normal subgroup of `G`, then `f(M)` is
trivial or a minimal normal subgroup of `H`. -/
theorem IsMinimalNormal.map_eq_bot_or {M : Subgroup G} (hM : IsMinimalNormal M) {f : G →* H}
    (hf : Function.Surjective f) : M.map f = ⊥ ∨ IsMinimalNormal (M.map f) := by
  refine or_iff_not_imp_left.mpr fun hne => ⟨hM.normal.map f hf, hne, fun L hL hL₀ hLM => ?_⟩
  have hK : (L.comap f ⊓ M).Normal := by
    have := hM.normal
    have := hL.comap f
    infer_instance
  have hmap : (L.comap f ⊓ M).map f = L := by
    refine le_antisymm ((Subgroup.map_mono inf_le_left).trans (Subgroup.map_comap_le f L))
      fun l hl => ?_
    obtain ⟨m, hm, rfl⟩ := hLM hl
    exact ⟨m, ⟨hl, hm⟩, rfl⟩
  have hK₀ : L.comap f ⊓ M ≠ ⊥ := by
    rintro h
    rw [h, Subgroup.map_bot] at hmap
    exact hL₀ hmap.symm
  rw [← hmap, hM.eq_of_le hK hK₀ inf_le_right]

/-- An isomorphism maps a minimal normal subgroup to a minimal normal subgroup. -/
theorem IsMinimalNormal.map_mulEquiv {M : Subgroup G} (hM : IsMinimalNormal M) (e : G ≃* H) :
    IsMinimalNormal (M.map (e : G →* H)) :=
  (hM.map_eq_bot_or e.surjective).resolve_left fun h =>
    hM.ne_bot ((Subgroup.map_eq_bot_iff_of_injective M e.injective).mp h)

/-- A surjective homomorphism maps the socle into the socle: `f(Soc G) ≤ Soc H`. -/
theorem map_socle_le_socle {f : G →* H} (hf : Function.Surjective f) :
    (socle G).map f ≤ socle H := by
  rw [Subgroup.map_le_iff_le_comap]
  refine socle_le fun M hM => Subgroup.map_le_iff_le_comap.mp ?_
  rcases hM.map_eq_bot_or hf with h | h
  · exact h.le.trans bot_le
  · exact h.le_socle

/-- An isomorphism maps the socle onto the socle. -/
theorem map_socle_mulEquiv (e : G ≃* H) : (socle G).map (e : G →* H) = socle H := by
  refine le_antisymm (map_socle_le_socle e.surjective) ?_
  rw [Subgroup.map_equiv_eq_comap_symm, ← Subgroup.map_le_iff_le_comap]
  exact map_socle_le_socle e.symm.surjective

variable (G) in
/-- The socle is a characteristic subgroup: every automorphism maps it onto itself. -/
instance characteristic_socle : (socle G).Characteristic :=
  Subgroup.characteristic_iff_map_eq.mpr fun e => map_socle_mulEquiv e

variable (G) in
/-- The socle is a normal subgroup. -/
instance normal_socle : (socle G).Normal :=
  inferInstance

/-- For `N ⊴ G`, the socle of the group `N`, viewed as a subgroup of `G`, is normal in `G`. -/
instance normal_map_subtype_socle (N : Subgroup G) [N.Normal] :
    ((socle N).map N.subtype).Normal where
  conj_mem x hx g := by
    obtain ⟨s, hs, rfl⟩ := hx
    refine ⟨MulAut.conjNormal g s, ?_, MulAut.conjNormal_apply g s⟩
    rw [← map_socle_mulEquiv (MulAut.conjNormal g)]
    exact ⟨s, hs, rfl⟩

/-- In a finite group, every nontrivial normal subgroup contains a minimal normal subgroup. -/
theorem exists_isMinimalNormal_le_of_ne_bot [Finite G] {N : Subgroup G} (hN : N.Normal)
    (hN₀ : N ≠ ⊥) : ∃ M : Subgroup G, IsMinimalNormal M ∧ M ≤ N := by
  -- Induct on the order of `N`: if `N` is not minimal normal, it properly contains a nontrivial
  -- normal subgroup of smaller order.
  suffices h : ∀ (c : ℕ) (N : Subgroup G), Nat.card N = c → N.Normal → N ≠ ⊥ →
      ∃ M : Subgroup G, IsMinimalNormal M ∧ M ≤ N from h _ N rfl hN hN₀
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro N hc hN hN₀
    by_cases hmin : IsMinimalNormal N
    · exact ⟨N, hmin, le_rfl⟩
    have hL : ∃ L : Subgroup G, L.Normal ∧ L ≠ ⊥ ∧ L < N := by
      by_contra hno
      exact hmin ⟨hN, hN₀, fun L hL hL₀ hLN =>
        by_contra fun hne => hno ⟨L, hL, hL₀, lt_of_le_of_ne hLN hne⟩⟩
    obtain ⟨L, hL, hL₀, hLN⟩ := hL
    obtain ⟨M, hM, hML⟩ := ih (Nat.card L) (hc ▸ Subgroup.card_lt_of_lt hLN) L rfl hL hL₀
    exact ⟨M, hM, hML.trans hLN.le⟩

/-- The socle of a finite nontrivial group is nontrivial: `1 < Soc(G)`. -/
theorem bot_lt_socle [Finite G] [Nontrivial G] : ⊥ < socle G := by
  obtain ⟨M, hM, -⟩ :=
    exists_isMinimalNormal_le_of_ne_bot (N := (⊤ : Subgroup G)) inferInstance top_ne_bot
  exact bot_lt_iff_ne_bot.mpr fun h => hM.ne_bot (le_bot_iff.mp (hM.le_socle.trans h.le))

end Erdos1162
