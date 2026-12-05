module

public import Erdos1162.NormalGenerationNumber
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.RepresentationTheory.Basic

/-! The vector space of an elementary abelian group and the conjugation representation.

An abelian group `A` whose elements satisfy `a ^ p = 1`, written additively as `Additive A`, is
a module over `ℤ/p`, in which the class of an integer `m` acts by `a ↦ a ^ m`. For an abelian
normal subgroup `N` of a group `G`, conjugation by elements of `G` gives a representation of `G`
on `Additive N` over `ℤ/p`; the additive group structure of `Additive N` comes from the scoped
instances of `IsMulCommutative`. If the conjugates of `t` elements of `N` span `Additive N` over
`ℤ/p`, these elements normally generate `N`, so the normal generation number of `N` is at
most `t`. -/

@[expose] public section

namespace Erdos1162

open Subgroup
open scoped IsMulCommutative

section Module

variable {A : Type*} [CommGroup A] {p : ℕ}

-- These module structures are instance-reducible, not reducible like `AddCommGroup.zmodModule`:
-- unfolding them at reducible transparency exposes the case split on `p` in
-- `AddCommGroup.zmodModule`, and coercing a linear map such as `ρ g` to a function then fails
-- when `p` is a variable.
/-- The `ℤ/p`-module structure on the additive form `Additive A` of an abelian group `A` whose
elements satisfy `a ^ p = 1`, in which the class of an integer `m` acts by `a ↦ a ^ m`. -/
@[instance_reducible]
def zmodModule (h : ∀ a : A, a ^ p = 1) : Module (ZMod p) (Additive A) :=
  AddCommGroup.zmodModule fun x => by
    rw [← ofMul_toMul x, ← ofMul_pow, h, ofMul_one]

/-- The `ℤ/p`-module structure on the additive form `Additive N` of an abelian subgroup `N` of a
group `G` whose elements satisfy `a ^ p = 1`, in which the class of an integer `m` acts by
`a ↦ a ^ m`. -/
@[instance_reducible]
def subgroupZModModule {G : Type*} [Group G] (N : Subgroup G) [IsMulCommutative N]
    (h : ∀ a ∈ N, a ^ p = 1) : Module (ZMod p) (Additive N) :=
  zmodModule fun a => Subtype.ext (by simpa using h a a.2)

end Module

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal] [IsMulCommutative N] (p : ℕ)
  [Module (ZMod p) (Additive N)]

/-- The conjugation representation `ρ_N` of `G` on `Additive N` over `ℤ/p`, for an abelian normal
subgroup `N` of `G`: `ρ_N(g)(v) = g v g⁻¹`, the product taken in `G`. -/
def conjRepresentation : Representation (ZMod p) G (Additive N) where
  toFun g := (MulEquiv.toAdditive (MulAut.conjNormal g)).toAddMonoidHom.toZModLinearMap p
  map_one' := LinearMap.ext fun v => by
    change Additive.ofMul (MulAut.conjNormal 1 v.toMul) = v
    rw [map_one]
    rfl
  map_mul' g h := LinearMap.ext fun v => by
    change Additive.ofMul (MulAut.conjNormal (g * h) v.toMul) =
      Additive.ofMul (MulAut.conjNormal g (MulAut.conjNormal h v.toMul))
    rw [map_mul]
    rfl

/-- The conjugation representation sends `v` to its conjugate `g v g⁻¹`, as an element of `N`. -/
@[simp]
theorem conjRepresentation_apply_eq_ofMul (g : G) (v : Additive N) :
    conjRepresentation N p g v = Additive.ofMul (MulAut.conjNormal g v.toMul) :=
  rfl

/-- The conjugation representation sends `v` to its conjugate `g v g⁻¹`, computed in `G`. -/
theorem coe_toMul_conjRepresentation_apply (g : G) (v : Additive N) :
    ((conjRepresentation N p g v).toMul : G) = g * (v.toMul : G) * g⁻¹ :=
  rfl

/-- The elements of the abelian normal subgroup `N` act trivially in the conjugation
representation. -/
theorem conjRepresentation_eq_one_of_mem {g : G} (hg : g ∈ N) : conjRepresentation N p g = 1 := by
  refine LinearMap.ext fun v => Additive.toMul.injective (Subtype.ext ?_)
  change g * (v.toMul : G) * g⁻¹ = v.toMul
  have hc : g * (v.toMul : G) = v.toMul * g :=
    congrArg Subtype.val (mul_comm (⟨g, hg⟩ : N) v.toMul)
  rw [hc, mul_inv_cancel_right]

/-- If the conjugates `ρ_N(g)(v i)` of `t` vectors `v i` of `Additive N` span `Additive N` over
`ℤ/p`, then the normal generation number of `N` in `G` is at most `t`. -/
theorem normalGenerationNumber_le_of_span_eq_top {t : ℕ} (v : Fin t → Additive N)
    (hv : Submodule.span (ZMod p)
      (Set.range fun x : G × Fin t => conjRepresentation N p x.1 (v x.2)) = ⊤) :
    normalGenerationNumber N ≤ t := by
  let f : Fin t → G := fun i => ((v i).toMul : G)
  apply normalGenerationNumber_le (f := f)
  refine le_antisymm (normalClosure_le_normal (Set.range_subset_iff.mpr fun i => (v i).toMul.2))
    fun a ha => ?_
  -- The vectors whose element lies in the normal closure form a `ℤ/p`-submodule.
  let W : Submodule (ZMod p) (Additive N) := AddSubgroup.toZModSubmodule p
    { carrier := {w | (w.toMul : G) ∈ normalClosure (Set.range f)}
      add_mem' := fun {x y} hx hy =>
        show (x.toMul : G) * y.toMul ∈ normalClosure (Set.range f) from mul_mem hx hy
      zero_mem' := show (1 : G) ∈ normalClosure (Set.range f) from one_mem _
      neg_mem' := fun {x} hx =>
        show (x.toMul : G)⁻¹ ∈ normalClosure (Set.range f) from inv_mem hx }
  have hW : Submodule.span (ZMod p)
      (Set.range fun x : G × Fin t => conjRepresentation N p x.1 (v x.2)) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨g, i⟩, rfl⟩
    change (((conjRepresentation N p g (v i)).toMul : N) : G) ∈ normalClosure (Set.range f)
    rw [coe_toMul_conjRepresentation_apply]
    exact normalClosure_normal.conj_mem _ (subset_normalClosure (Set.mem_range_self (f := f) i)) g
  have hmem : Additive.ofMul (⟨a, ha⟩ : N) ∈ W := hW (by rw [hv]; exact Submodule.mem_top)
  exact hmem

end Erdos1162
