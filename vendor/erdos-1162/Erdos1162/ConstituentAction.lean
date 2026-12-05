module

public import Erdos1162.IsotypicConstituents
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.GroupTheory.Index
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# The action on the constituents of large multiplicity

Let `M` be a module over the group ring `k[G] = MonoidAlgebra k G` (for `k = ℤ`, the integral group
ring), with a choice of constituents `S_c` of its isotypic components `c`. Each `g ∈ G` acts on `M`
through the basis element `g` of `k[G]` and maps every submodule into itself, so it permutes each
constituent. For `t ∈ ℕ`, the action on the constituents of large multiplicity is the homomorphism
`α_t : G → ∏_{c ∈ 𝒞_{>t}} Sym(S_c)`, `α_t(g)_c(s) = g s`, over the isotypic components `c` of
multiplicity greater than `t`.

An element `g` lies in the kernel of `α_t` exactly when it fixes every element of the part of
large multiplicity `M_{>t}`. If `M` is finite and every constituent `S_c` with `c ∈ 𝒞_{>t}` has at
most `b` elements, the kernel of `α_t` has index at most `(b!)^h` in `G`, where `h = |𝒞_{>t}|`.
-/

@[expose] public section

namespace Erdos1162

variable {k G M : Type*} [Ring k] [Group G] [AddCommGroup M] [Module (MonoidAlgebra k G) M]

namespace IsotypicConstituents

/-- The action on the constituents of large multiplicity: the homomorphism
`α_t : G → ∏_{c ∈ 𝒞_{>t}} Sym(S_c)` over the isotypic components `c` of multiplicity greater than
`t`, with `α_t(g)_c(s) = g s`, where `g` acts through the basis element `g` of `k[G]`. Its component
at `c` sends `g` to the unit `g` of `k[G]` and then to the permutation of `S_c` by which that unit
acts. -/
noncomputable def largeMultiplicityAction (κ : IsotypicConstituents (MonoidAlgebra k G) M)
    (t : ℕ) :
    G →* ∀ c : largeMultiplicityComponents (MonoidAlgebra k G) M t, Equiv.Perm (κ.constituent c) :=
  MonoidHom.pi fun c =>
    (MulAction.toPermHom (MonoidAlgebra k G)ˣ (κ.constituent c)).comp
      (MonoidAlgebra.of k G).toHomUnits

variable (κ : IsotypicConstituents (MonoidAlgebra k G) M) (t : ℕ)

/-- The permutation `α_t(g)_c` sends `s ∈ S_c` to `g s`. -/
@[simp]
theorem coe_largeMultiplicityAction_apply (g : G)
    (c : largeMultiplicityComponents (MonoidAlgebra k G) M t) (s : κ.constituent c) :
    ((κ.largeMultiplicityAction t g c s : κ.constituent c) : M) =
      MonoidAlgebra.of k G g • (s : M) :=
  rfl

/-- An element `g ∈ G` lies in the kernel of the action on the constituents of large multiplicity
exactly when `g` fixes every element of the part of large multiplicity `M_{>t}`. -/
theorem mem_ker_largeMultiplicityAction_iff (g : G) :
    g ∈ (κ.largeMultiplicityAction t).ker ↔
      ∀ x ∈ largeMultiplicityPart (MonoidAlgebra k G) M t, MonoidAlgebra.of k G g • x = x := by
  rw [κ.smul_eq_self_on_largeMultiplicityPart_iff, MonoidHom.mem_ker]
  constructor
  · intro h c hc s hs
    exact congrArg (fun σ => ((σ ⟨c, hc⟩ ⟨s, hs⟩ : κ.constituent c) : M)) h
  · intro h
    funext c
    exact Equiv.ext fun s => Subtype.ext (h c c.2 s s.2)

/-- If `M` is finite and every constituent `S_c` of an isotypic component `c` of multiplicity
greater than `t` has at most `b` elements, then the kernel of the action on the constituents of
large multiplicity has index at most `(b!)^h` in `G`, where `h` is the number of these
components. -/
theorem index_ker_largeMultiplicityAction_le [Finite M] {b : ℕ}
    (hb : ∀ c ∈ largeMultiplicityComponents (MonoidAlgebra k G) M t,
      Nat.card (κ.constituent c) ≤ b) :
    (κ.largeMultiplicityAction t).ker.index ≤
      b.factorial ^ (largeMultiplicityComponents (MonoidAlgebra k G) M t).ncard := by
  set C := largeMultiplicityComponents (MonoidAlgebra k G) M t
  -- Each constituent `S_c` with `c ∈ 𝒞_{>t}` embeds into `Fin b`, so each permutation of `S_c`
  -- extends to a permutation of `Fin b`, and the product of the `Sym(S_c)` embeds into the
  -- functions `𝒞_{>t} → Sym(Fin b)`.
  let ι (c : C) : κ.constituent c ↪ Fin b :=
    (Finite.equivFin (κ.constituent c)).toEmbedding.trans (Fin.castLEEmb (hb c c.2))
  let F : (∀ c : C, Equiv.Perm (κ.constituent c)) → C → Equiv.Perm (Fin b) :=
    fun σ c => Equiv.Perm.viaEmbeddingHom (ι c) (σ c)
  have hF : Function.Injective F := fun σ τ h =>
    funext fun c => Equiv.Perm.viaEmbeddingHom_injective (ι c) (congrFun h c)
  rw [Subgroup.index_ker]
  calc Nat.card (κ.largeMultiplicityAction t).range
      ≤ Nat.card (∀ c : C, Equiv.Perm (κ.constituent c)) := Subgroup.card_le_card_group _
    _ ≤ Nat.card (C → Equiv.Perm (Fin b)) := Nat.card_le_card_of_injective F hF
    _ = b.factorial ^ C.ncard := by
        rw [Nat.card_fun, Nat.card_perm, Nat.card_fin, Nat.card_coe_set_eq]

end IsotypicConstituents

end Erdos1162
