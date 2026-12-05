module

public import Erdos1162.WreathProduct
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The imprimitive action of a wreath product

The wreath product `W(B, Q, I)` acts on `Y × I`, for a set `Y` with an action of `B`, by
`(b, q) • (y, i) = (b (q • i) • y, q • i)`. This action is faithful when `Y` is nonempty and both
factor actions are faithful. For `Y = Fin u` and a numbering `I ≃ Fin s`, it is transported to a
permutation action on `Fin (u * s)`.
-/

@[expose] public section

namespace Erdos1162

namespace WreathProduct

variable {B Q I Y : Type*} [Group B] [Group Q] [MulAction Q I] [MulAction B Y]

/-- The imprimitive scalar action `(b, q) • (y, i) = (b (q • i) • y, q • i)` on `Y × I`. -/
instance imprimitiveSMul : SMul (WreathProduct B Q I) (Y × I) where
  smul w x := (w.left (w.right • x.2) • x.1, w.right • x.2)

/-- The imprimitive action sends `(y, i)` under `(b, q)` to `(b (q • i) • y, q • i)`. -/
theorem smul_def (w : WreathProduct B Q I) (x : Y × I) :
    w • x = (w.left (w.right • x.2) • x.1, w.right • x.2) :=
  rfl

/-- The point inside the block of `(b, q) • (y, i)` is `b (q • i) • y`. -/
@[simp]
theorem smul_fst (w : WreathProduct B Q I) (x : Y × I) :
    (w • x).1 = w.left (w.right • x.2) • x.1 :=
  rfl

/-- The block of `(b, q) • (y, i)` is `q • i`. -/
@[simp]
theorem smul_snd (w : WreathProduct B Q I) (x : Y × I) : (w • x).2 = w.right • x.2 :=
  rfl

/-- `(b, q) • (y, i) = (b (q • i) • y, q • i)` for a pair `(y, i)`. -/
@[simp]
theorem smul_mk (w : WreathProduct B Q I) (y : Y) (i : I) :
    w • (y, i) = (w.left (w.right • i) • y, w.right • i) :=
  rfl

/-- The imprimitive action `(b, q) • (y, i) = (b (q • i) • y, q • i)` on `Y × I`: the coordinate
applied to the point inside the block is the one indexed by its destination. -/
instance imprimitiveAction : MulAction (WreathProduct B Q I) (Y × I) where
  one_smul x := by simp [smul_def]
  mul_smul w v x := by simp [smul_def, smul_smul]

/-- The imprimitive action is faithful when `Y` is nonempty and the actions of `B` on `Y` and of
`Q` on `I` are faithful. -/
instance faithfulSMul [Nonempty Y] [FaithfulSMul B Y] [FaithfulSMul Q I] :
    FaithfulSMul (WreathProduct B Q I) (Y × I) where
  eq_of_smul_eq_smul := by
    intro w v h
    obtain ⟨y⟩ := ‹Nonempty Y›
    have hright : w.right = v.right :=
      FaithfulSMul.eq_of_smul_eq_smul fun i => by simpa using congrArg Prod.snd (h (y, i))
    refine ext (fun j => FaithfulSMul.eq_of_smul_eq_smul fun z : Y => ?_) hright
    simpa [hright] using congrArg Prod.fst (h (z, w.right⁻¹ • j))

variable (B Q I Y) in
/-- The imprimitive action as a homomorphism to the permutations of `Y × I`. -/
def toPerm : WreathProduct B Q I →* Equiv.Perm (Y × I) :=
  MulAction.toPermHom (WreathProduct B Q I) (Y × I)

/-- The permutation of `w` sends `x` to `w • x`. -/
@[simp]
theorem toPerm_apply (w : WreathProduct B Q I) (x : Y × I) : toPerm B Q I Y w x = w • x :=
  rfl

/-- The permutation homomorphism of a faithful imprimitive action is injective. -/
theorem toPerm_injective [Nonempty Y] [FaithfulSMul B Y] [FaithfulSMul Q I] :
    Function.Injective (toPerm B Q I Y) :=
  MulAction.toPerm_injective

variable (B Q) in
/-- The imprimitive action on `Fin u × I`, transported to `Fin (u * s)` by numbering the blocks
with `e : I ≃ Fin s` and the pairs with `finProdFinEquiv`. -/
def toPermOfNumbering (u : ℕ) [MulAction B (Fin u)] {s : ℕ} (e : I ≃ Fin s) :
    WreathProduct B Q I →* Equiv.Perm (Fin (u * s)) :=
  ((Equiv.prodCongr (Equiv.refl (Fin u)) e).trans finProdFinEquiv).permCongrHom.toMonoidHom.comp
    (toPerm B Q I (Fin u))

/-- The numbered imprimitive action sends the point numbered by `(y, e i)` to the point numbered
by the image of `(y, i)`. -/
theorem toPermOfNumbering_apply (u : ℕ) [MulAction B (Fin u)] {s : ℕ} (e : I ≃ Fin s)
    (w : WreathProduct B Q I) (y : Fin u) (i : I) :
    toPermOfNumbering B Q u e w (finProdFinEquiv (y, e i)) =
      finProdFinEquiv (w.left (w.right • i) • y, e (w.right • i)) := by
  have h : ((Equiv.prodCongr (Equiv.refl (Fin u)) e).trans finProdFinEquiv).symm
      (finProdFinEquiv (y, e i)) = (y, i) := by
    rw [Equiv.symm_apply_eq]
    rfl
  show ((Equiv.prodCongr (Equiv.refl (Fin u)) e).trans finProdFinEquiv)
      (w • ((Equiv.prodCongr (Equiv.refl (Fin u)) e).trans finProdFinEquiv).symm
        (finProdFinEquiv (y, e i))) = _
  rw [h]
  rfl

/-- The numbered imprimitive action is injective when `u > 0` and the actions of `B` on `Fin u`
and of `Q` on `I` are faithful. -/
theorem toPermOfNumbering_injective {u : ℕ} [MulAction B (Fin u)] [FaithfulSMul B (Fin u)]
    [FaithfulSMul Q I] (hu : 0 < u) {s : ℕ} (e : I ≃ Fin s) :
    Function.Injective (toPermOfNumbering B Q u e) := by
  have : Nonempty (Fin u) := ⟨⟨0, hu⟩⟩
  rw [toPermOfNumbering, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom]
  exact (Equiv.permCongrHom _).injective.comp toPerm_injective

end WreathProduct

end Erdos1162
