module

public import Erdos1162.CyclicBlockCoordinateExistence
public import Erdos1162.NormalGenerationNumber
public import Erdos1162.NilpotentOperatorGeneration
public import Erdos1162.PrimeCycleFixedSpace
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Normal generation in prime translation kernels

For cyclic block coordinates of prime modulus `p`, `normalSpace` is the image in `(ZMod p)^I` of a
subgroup of `U` contained in the translation kernel. For `N` normal in `U` and contained in that
kernel, the normal generation number of `N` is at most `|I|` (`normalGen_le_card`), and at most
`|I|/p` when some element of `U` permutes the blocks freely with order `p`
(`normalGen_le_div_of_free_top`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace Erdos1162.CyclicBlockCoordinates

variable {p : ℕ} [Fact p.Prime] {X I : Type} {U : Subgroup (Equiv.Perm X)}
  (F : CyclicBlockCoordinates U p I)

/-- The image of a normal subgroup in the translation coordinates. -/
def normalSpace (N : Subgroup U) (hN : N ≤ F.blockKernel) : Submodule (ZMod p) (I → ZMod p) :=
  (AddMonoidHom.toMultiplicativeRight.symm (F.displacementVector.comp (Subgroup.inclusion hN))).range.toZModSubmodule p

omit [Fact p.Prime] in
private theorem mem_normalSpace (N : Subgroup U) (hN : N ≤ F.blockKernel) (v : I → ZMod p) :
    v ∈ F.normalSpace N hN ↔
      ∃ n : N, F.displacement (⟨n.val,hN n.property⟩ : F.blockKernel) = v := by
  rfl

private def shift (g : U) : Module.End (ZMod p) (I → ZMod p) where
  toFun v i := v ((F.blockPerm g)⁻¹ i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem shift_mem (N : Subgroup U) [N.Normal] (hN : N ≤ F.blockKernel)
    (g : U) {v : I → ZMod p} (hv : v ∈ F.normalSpace N hN) :
    F.shift g v ∈ F.normalSpace N hN := by
  obtain ⟨n,rfl⟩ := (F.mem_normalSpace N hN v).mp hv
  apply (F.mem_normalSpace N hN _).mpr
  let k : F.blockKernel := ⟨n.val,hN n.property⟩
  let gn : N := ⟨g*n.val*g⁻¹, (inferInstance : N.Normal).conj_mem _ n.property g⟩
  refine ⟨gn,?_⟩
  funext i
  change F.displacement (MulAut.conjNormal g k) i = F.displacement k ((F.blockPerm g)⁻¹ i)
  rw [MulAut.conjNormal_apply]
  exact F.displacement_conj g k.2 i

private def shiftOn (N : Subgroup U) [N.Normal] (hN : N ≤ F.blockKernel) (g : U) :
    Module.End (ZMod p) (F.normalSpace N hN) :=
  (F.shift g).restrict (fun _ hv => F.shift_mem N hN g hv)

private theorem shiftOn_pow_apply (N : Subgroup U) [N.Normal] (hN : N ≤ F.blockKernel)
    (g : U) (n : ℕ) (v : F.normalSpace N hN) (i : I) :
    (((F.shiftOn N hN g)^n) v).val i = v.val (((F.blockPerm g)^n)⁻¹ i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (((F.shiftOn N hN g)^n) v).val ((F.blockPerm g)⁻¹ i) = _
    rw [ih, pow_succ', mul_inv_rev, Equiv.Perm.mul_apply]

private theorem sub_one_isNilpotent {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (T : Module.End (ZMod p) V) (hT : T^p = 1) : IsNilpotent (T-1) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · let : Subsingleton V := hV
    exact ⟨1,Subsingleton.elim _ _⟩
  · let : Nontrivial V := hV
    let : CharP (Module.End (ZMod p) V) p :=
      charP_of_injective_ringHom (FaithfulSMul.algebraMap_injective (ZMod p) (Module.End (ZMod p) V)) p
    refine ⟨p,?_⟩
    rw [sub_pow_char_of_commute p (Commute.one_right T),hT,one_pow,sub_self]

private theorem normalGen_le_of_shift_generators (N : Subgroup U) [N.Normal]
    (hN : N ≤ F.blockKernel) (g : U) {t : ℕ} (a : Fin t → F.normalSpace N hN)
    (ha : Submodule.span (ZMod p) (Set.range fun j : ℕ × Fin t =>
      ((F.shiftOn N hN g-1)^j.1) (a j.2)) = ⊤) : normalGenerationNumber N ≤ t := by
  choose x hx using fun i => (F.mem_normalSpace N hN (a i).val).mp (a i).property
  let z : Fin t → U := fun i => (x i).val
  let H := Subgroup.normalClosure (Set.range z)
  have hHN : H ≤ N := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    exact (x i).property
  have hHK : H ≤ F.blockKernel := hHN.trans hN
  let W := (F.normalSpace H hHK).comap (F.normalSpace N hN).subtype
  have hseed (i : Fin t) : a i ∈ W := by
    change (a i).val ∈ F.normalSpace H hHK
    exact (F.mem_normalSpace H hHK _).mpr
      ⟨⟨z i,Subgroup.subset_normalClosure (Set.mem_range_self i)⟩,hx i⟩
  let D : Module.End (ZMod p) (F.normalSpace N hN) := F.shiftOn N hN g-1
  have hstable (v : F.normalSpace N hN) (hv : v ∈ W) : D v ∈ W := by
    change v.val ∈ F.normalSpace H hHK at hv
    change F.shift g v.val - v.val ∈ F.normalSpace H hHK
    exact (F.normalSpace H hHK).sub_mem (F.shift_mem H hHK g hv) hv
  have hspan : (⊤ : Submodule (ZMod p) (F.normalSpace N hN)) ≤ W := by
    rw [← ha]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨n,i⟩,rfl⟩
    change (D^n) (a i) ∈ W
    induction n with
    | zero => simpa only [pow_zero,Module.End.one_apply] using hseed i
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply]
      exact hstable _ ih
  apply normalGenerationNumber_le (f := z)
  apply le_antisymm hHN
  intro n hn
  let k : F.blockKernel := ⟨n,hN hn⟩
  let v : F.normalSpace N hN := ⟨F.displacement k,(F.mem_normalSpace N hN _).mpr ⟨⟨n,hn⟩,rfl⟩⟩
  have hvW : v ∈ W := hspan (show v ∈ (⊤ : Submodule (ZMod p) (F.normalSpace N hN)) from trivial)
  have hv : v.val ∈ F.normalSpace H hHK := hvW
  obtain ⟨y,hy⟩ := (F.mem_normalSpace H hHK _).mp hv
  have he : (⟨y.val,hHK y.property⟩ : F.blockKernel) = k :=
    F.displacementVector_injective (congrArg Multiplicative.ofAdd hy)
  have hey : y.val = n := congrArg Subtype.val he
  exact hey ▸ y.property

private theorem normalGen_le_finrank_ker (N : Subgroup U) [N.Normal] (hN : N ≤ F.blockKernel)
    [Finite I] (g : U) (hg : (F.blockPerm g)^p = 1) :
    normalGenerationNumber N ≤ Module.finrank (ZMod p) (F.shiftOn N hN g-1).ker := by
  let : Fintype I := Fintype.ofFinite _
  let T := F.shiftOn N hN g
  have hT : T^p = 1 := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext i
    rw [show ((T^p) v).val i = v.val (((F.blockPerm g)^p)⁻¹ i) from F.shiftOn_pow_apply N hN g p v i, hg]
    rfl
  obtain ⟨a,ha⟩ := exists_span_nilpotent_iterates (T-1) (sub_one_isNilpotent T hT)
  exact F.normalGen_le_of_shift_generators N hN g a ha

/-- Without restrictions on the top action, the coordinate degree bounds
ambient normal generation of each normal subgroup of the translation kernel. -/
theorem normalGen_le_card (N : Subgroup U) [N.Normal] (hN : N ≤ F.blockKernel)
    [Finite I] : normalGenerationNumber N ≤ Nat.card I := by
  let : Fintype I := Fintype.ofFinite _
  have h₁ := F.normalGen_le_finrank_ker N hN 1 (by simp)
  have h₂ := Submodule.finrank_le (F.shiftOn N hN 1-1).ker
  have h₃ := Submodule.finrank_le (F.normalSpace N hN)
  simpa only [Module.finrank_pi,Nat.card_eq_fintype_card] using h₁.trans (h₂.trans h₃)

/-- A lift of a free prime-order block permutation bounds normal generation
by its number of cycles. -/
theorem normalGen_le_div_of_free_top (N : Subgroup U) [N.Normal] (hN : N ≤ F.blockKernel)
    [Finite I] (g : U) (hg : orderOf (F.blockPerm g) = p) (hfree : ∀ i : I, F.blockPerm g i ≠ i) :
    normalGenerationNumber N ≤ Nat.card I/p := by
  let : Fintype I := Fintype.ofFinite _
  let D := F.shiftOn N hN g-1
  let f : D.ker →ₗ[ZMod p] I → ZMod p := (F.normalSpace N hN).subtype.comp D.ker.subtype
  have hf : Function.Injective f := Subtype.val_injective.comp Subtype.val_injective
  have hf' : Function.Injective f.rangeRestrict := fun a b h =>
    hf (show f a = f b from congrArg (fun v : f.range => v.val) h)
  have hdim := LinearMap.finrank_le_finrank_of_injective hf'
  have hfix (v : I → ZMod p) (hv : v ∈ f.range) (i : I) : v (F.blockPerm g i) = v i := by
    obtain ⟨a,rfl⟩ := hv
    have ha := a.property
    change (F.shiftOn N hN g-1) a.val = 0 at ha
    have ht : F.shiftOn N hN g a.val = a.val := sub_eq_zero.mp ha
    have h := congrArg (fun v : F.normalSpace N hN => v.val (F.blockPerm g i)) ht
    change a.val.val ((F.blockPerm g)⁻¹ (F.blockPerm g i)) = a.val.val (F.blockPerm g i) at h
    change a.val.val (F.blockPerm g i) = a.val.val i
    simpa only [Equiv.Perm.inv_def,Equiv.symm_apply_apply] using h.symm
  have hgpow : (F.blockPerm g)^p = 1 := by simpa only [hg] using pow_orderOf_eq_one (F.blockPerm g)
  apply (F.normalGen_le_finrank_ker N hN g hgpow).trans (hdim.trans ?_)
  exact finrank_le_div_of_prime_cycle_fixed (Fact.out : p.Prime) (F.blockPerm g) hg hfree f.range hfix

end Erdos1162.CyclicBlockCoordinates
