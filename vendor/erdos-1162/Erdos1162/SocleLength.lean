module

public import Erdos1162.Socle
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Socle length

The upper socle series of a group `G` starts at `Soc_0(G) = 1`, and `Soc_{k+1}(G)` is the preimage
of `Soc(G / Soc_k(G))`; it shifts by one step on passing to `G / Soc(G)`. So the statement
`sl(G) ≤ n` that the series reaches `G` after `n` steps is defined by recursion on `n`:
`sl(G) ≤ 0` holds when `G` is trivial, and `sl(G) ≤ n + 1` holds when `sl(G / Soc G) ≤ n`. This is
`HasSocleLengthAtMost G n`, defined for every group; the series of an infinite group need not reach
the whole group, so no length function is defined.

The bound is monotone in `n` and holds for every `n` when `G` is trivial. A finite group `G` has
`sl(G) ≤ |G|`, because passing from a nontrivial finite group to its quotient by the socle lowers
the order. Bounds pass to surjective images, so isomorphic groups and quotient groups satisfy the
same bounds, and if `X ⊴ G` with `X ≤ Soc(G)` and `sl(G / X) ≤ n`, then `sl(G) ≤ n + 1`.
-/

@[expose] public section

universe u v

namespace Erdos1162

/-- The socle length bound `sl(G) ≤ n`: the upper socle series of `G` reaches `G` after `n` steps.
By recursion on `n`, `sl(G) ≤ 0` means that `G` is trivial, and `sl(G) ≤ n + 1` means
`sl(G / Soc G) ≤ n`. -/
def HasSocleLengthAtMost : (G : Type u) → [Group G] → ℕ → Prop
  | G, _, 0 => Subsingleton G
  | G, _, n + 1 => HasSocleLengthAtMost (G ⧸ socle G) n

variable {G : Type u} {H : Type v} [Group G] [Group H] {n m : ℕ}

/-- `sl(G) ≤ 0` exactly when `G` is trivial. -/
theorem hasSocleLengthAtMost_zero_iff : HasSocleLengthAtMost G 0 ↔ Subsingleton G :=
  Iff.rfl

/-- `sl(G) ≤ n + 1` exactly when `sl(G / Soc G) ≤ n`. -/
theorem hasSocleLengthAtMost_succ_iff :
    HasSocleLengthAtMost G (n + 1) ↔ HasSocleLengthAtMost (G ⧸ socle G) n :=
  Iff.rfl

variable (G n) in
/-- A trivial group has socle length at most `n` for every `n`. -/
theorem HasSocleLengthAtMost.of_subsingleton [Subsingleton G] : HasSocleLengthAtMost G n := by
  induction n generalizing G with
  | zero => exact ‹Subsingleton G›
  | succ n ih =>
    have := (QuotientGroup.mk'_surjective (socle G)).subsingleton
    exact ih (G ⧸ socle G)

/-- Socle length bounds are monotone: `sl(G) ≤ n` and `n ≤ m` give `sl(G) ≤ m`. -/
theorem HasSocleLengthAtMost.mono (h : HasSocleLengthAtMost G n) (hnm : n ≤ m) :
    HasSocleLengthAtMost G m := by
  induction n generalizing G m with
  | zero =>
    have : Subsingleton G := h
    exact of_subsingleton G m
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => exact ih (G := G ⧸ socle G) h (by omega)

/-- Socle length bounds pass along isomorphisms: if `G ≃ H` and `sl(G) ≤ n`, then
`sl(H) ≤ n`. -/
theorem HasSocleLengthAtMost.of_mulEquiv (e : G ≃* H) (h : HasSocleLengthAtMost G n) :
    HasSocleLengthAtMost H n := by
  induction n generalizing G H with
  | zero =>
    have : Subsingleton G := h
    exact (hasSocleLengthAtMost_zero_iff (G := H)).mpr e.symm.injective.subsingleton
  | succ n ih =>
    exact hasSocleLengthAtMost_succ_iff.mpr
      (ih (QuotientGroup.congr (socle G) (socle H) e (map_socle_mulEquiv e))
        (hasSocleLengthAtMost_succ_iff.mp h))

/-- Isomorphic groups satisfy the same socle length bounds. -/
theorem hasSocleLengthAtMost_congr (e : G ≃* H) :
    HasSocleLengthAtMost G n ↔ HasSocleLengthAtMost H n :=
  ⟨fun h => h.of_mulEquiv e, fun h => h.of_mulEquiv e.symm⟩

/-- Quotient groups satisfy the same socle length bounds: `sl(G / X) ≤ n` when `sl(G) ≤ n`. -/
theorem HasSocleLengthAtMost.quotient (X : Subgroup G) [X.Normal] (h : HasSocleLengthAtMost G n) :
    HasSocleLengthAtMost (G ⧸ X) n := by
  induction n generalizing G with
  | zero =>
    have : Subsingleton G := h
    exact (hasSocleLengthAtMost_zero_iff (G := G ⧸ X)).mpr
      (QuotientGroup.mk'_surjective X).subsingleton
  | succ n ih =>
    -- With `Y` the preimage of `Soc(G / X)`, both `(G / X) / Soc(G / X)` and a quotient of
    -- `G / Soc(G)` are isomorphic to `G / Y`.
    let Y : Subgroup G := (socle (G ⧸ X)).comap (QuotientGroup.mk' X)
    have : Y.Normal := Subgroup.Normal.comap inferInstance _
    have hXY : X ≤ Y := fun x hx => by
      change QuotientGroup.mk' X x ∈ socle (G ⧸ X)
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
      exact one_mem _
    have hsY : socle G ≤ Y :=
      Subgroup.map_le_iff_le_comap.mp (map_socle_le_socle (QuotientGroup.mk'_surjective X))
    have hG : HasSocleLengthAtMost (G ⧸ Y) n :=
      (ih (Y.map (QuotientGroup.mk' (socle G))) (hasSocleLengthAtMost_succ_iff.mp h)).of_mulEquiv
        (QuotientGroup.quotientQuotientEquivQuotient (socle G) Y hsY)
    exact hasSocleLengthAtMost_succ_iff.mpr (hG.of_mulEquiv
      ((QuotientGroup.quotientQuotientEquivQuotient X Y hXY).symm.trans
        (QuotientGroup.quotientMulEquivOfEq (Subgroup.map_comap_eq_self_of_surjective
          (QuotientGroup.mk'_surjective X) (socle (G ⧸ X))))))

/-- Socle length bounds pass to surjective images: if `f : G → H` is surjective and
`sl(G) ≤ n`, then `sl(H) ≤ n`. -/
theorem HasSocleLengthAtMost.of_surjective (f : G →* H) (hf : Function.Surjective f)
    (h : HasSocleLengthAtMost G n) : HasSocleLengthAtMost H n :=
  (h.quotient f.ker).of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective f hf)

/-- If `X ⊴ G` lies in the socle and `sl(G / X) ≤ n`, then `sl(G) ≤ n + 1`. -/
theorem HasSocleLengthAtMost.succ_of_quotient (X : Subgroup G) [X.Normal] (hX : X ≤ socle G)
    (h : HasSocleLengthAtMost (G ⧸ X) n) : HasSocleLengthAtMost G (n + 1) :=
  hasSocleLengthAtMost_succ_iff.mpr
    (h.of_surjective (QuotientGroup.map X (socle G) (MonoidHom.id G) hX)
      (QuotientGroup.map_surjective_of_surjective X (socle G) (MonoidHom.id G)
        (QuotientGroup.mk'_surjective (socle G)) hX))

/-- If `f : G → H` is surjective with kernel in the socle and `sl(H) ≤ n`, then
`sl(G) ≤ n + 1`. -/
theorem HasSocleLengthAtMost.succ_of_surjective (f : G →* H) (hf : Function.Surjective f)
    (hker : f.ker ≤ socle G) (h : HasSocleLengthAtMost H n) : HasSocleLengthAtMost G (n + 1) :=
  succ_of_quotient f.ker hker
    ((hasSocleLengthAtMost_congr (QuotientGroup.quotientKerEquivOfSurjective f hf)).mpr h)

/-- A finite group satisfies `sl(G) ≤ |G|`. -/
theorem HasSocleLengthAtMost.of_finite [Finite G] : HasSocleLengthAtMost G (Nat.card G) := by
  suffices ∀ (k : ℕ) (G : Type u) [Group G] [Finite G], Nat.card G ≤ k →
      HasSocleLengthAtMost G k from this _ G le_rfl
  intro k
  induction k with
  | zero =>
    intro G _ _ hG
    have := Nat.card_pos (α := G)
    omega
  | succ k ih =>
    intro G _ _ hG
    rcases subsingleton_or_nontrivial G with hG₁ | hG₁
    · exact of_subsingleton G _
    · refine ih (G ⧸ socle G) (Nat.le_of_lt_succ (lt_of_lt_of_le ?_ hG))
      have h₁ := (Subgroup.one_lt_card_iff_ne_bot (socle G)).mpr bot_lt_socle.ne'
      have h₂ := Subgroup.index_mul_card (socle G)
      rw [Subgroup.index] at h₂
      rw [← h₂]
      exact lt_mul_of_one_lt_right Nat.card_pos h₁

end Erdos1162
