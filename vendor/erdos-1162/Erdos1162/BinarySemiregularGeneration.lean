module

public import Erdos1162.BinaryPermutationGeneration
public import Erdos1162.CyclicFixedSpace
public import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic

/-!
# Generators for a semiregular permutation of order four

`generated_le_quarter_of_semiregular_four` shows that if an element `g` of `G` acts on a finite set
`I` with `g^4` trivial and `g^2` fixing no point, then every `G`-stable subspace of `𝔽₂^I` is
generated under `G` by `|I| / 4` elements. The proof uses that `T - 1` is nilpotent when `T^4 = 1`
over `𝔽₂`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv MulAction

namespace Erdos1162.BinaryPermutationGeneration

private theorem sub_one_isNilpotent_of_fourth {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (T : Module.End (ZMod 2) V) (hT : T^4 = 1) : IsNilpotent (T-1) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · let : Subsingleton V := hV
    exact ⟨1,Subsingleton.elim _ _⟩
  · let : Nontrivial V := hV
    let : CharP (Module.End (ZMod 2) V) 2 :=
      charP_of_injective_ringHom (FaithfulSMul.algebraMap_injective (ZMod 2) (Module.End (ZMod 2) V)) 2
    refine ⟨4,?_⟩
    change (T-1)^(2^2) = 0
    rw [sub_pow_char_pow_of_commute 2 2 (Commute.one_right T),show (2:ℕ)^2 = 4 by decide,
      hT,one_pow,sub_self]

/-- A semiregular order-four permutation gives one seed per four positions. -/
theorem generated_le_quarter_of_semiregular_four {G I : Type*} [Group G] [Finite I]
    [MulAction G I] (g : G) (hfour : ∀ i : I, g^4 • i = i)
    (hfree : ∀ i : I, g^2 • i ≠ i)
    (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M) :
    Generated G M (Nat.card I / 4) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let T : Module.End (ZMod 2) M := (shift g).restrict (fun v hv => hM g v hv)
  have hpow (n : ℕ) (v : M) (i : I) : ((T^n) v).val i = v.val ((g^n)⁻¹ • i) := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply]
      change ((T^n) v).val (g⁻¹ • i) = _
      rw [ih,pow_succ',mul_inv_rev,mul_smul]
  have hT : T^4 = 1 := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext i
    rw [hpow]
    change v.val ((g^4)⁻¹ • i) = v.val i
    rw [← hfour ((g^4)⁻¹ • i),smul_inv_smul]
  let D := T-1
  let n := Module.finrank (ZMod 2) D.ker
  obtain ⟨a,ha⟩ := exists_span_nilpotent_iterates D (sub_one_isNilpotent_of_fourth T hT)
  let W := Submodule.span (ZMod 2) (Set.range fun gi : G × Fin n => shift gi.1 (a gi.2).val)
  have hW : W ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u,i⟩,rfl⟩
    exact hM u _ (a i).property
  have hstableW (v : I → ZMod 2) (hv : v ∈ W) : shift g v ∈ W := by
    change v ∈ W.comap (shift g)
    refine (Submodule.map_le_iff_le_comap.mp ?_) hv
    change (Submodule.span (ZMod 2)
      (Set.range fun gi : G × Fin n => shift gi.1 (a gi.2).val)).map (shift g) ≤ W
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨⟨u,i⟩,rfl⟩,rfl⟩
    apply Submodule.subset_span
    refine ⟨(g*u,i),?_⟩
    funext j
    simp only [shift_apply,mul_inv_rev,mul_smul]
  have htop : (⊤ : Submodule (ZMod 2) M) ≤ W.comap M.subtype := by
    rw [← ha]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,i⟩,rfl⟩
    change ((D^j) (a i)).val ∈ W
    induction j with
    | zero =>
      rw [pow_zero,Module.End.one_apply]
      exact Submodule.subset_span ⟨(1,i),by funext j; simp⟩
    | succ j ih =>
      rw [pow_succ',Module.End.mul_apply]
      change shift g ((D^j) (a i)).val - ((D^j) (a i)).val ∈ W
      exact W.sub_mem (hstableW _ ih) ih
  have hgen : Generated G M n := by
    refine ⟨a,le_antisymm hW ?_⟩
    intro v hv
    exact htop (show (⟨v,hv⟩ : M) ∈ (⊤ : Submodule (ZMod 2) M) from trivial)
  let f : D.ker →ₗ[ZMod 2] I → ZMod 2 := M.subtype.comp D.ker.subtype
  have hf : Function.Injective f := Subtype.val_injective.comp Subtype.val_injective
  have hmap : Function.Injective f.rangeRestrict := fun a b h =>
    hf (show f a = f b from congrArg (fun v : f.range => v.val) h)
  have hdim := LinearMap.finrank_le_finrank_of_injective hmap
  let P := MulAction.toPermHom G I g
  have hp4 : P^4 = 1 := by
    change (MulAction.toPermHom G I g)^4 = 1
    rw [← map_pow]
    exact Equiv.ext hfour
  have hp2 (i : I) : (P^2) i ≠ i := by
    change ((MulAction.toPermHom G I g)^2) i ≠ i
    rw [← map_pow]
    exact hfree i
  have hfix (v : I → ZMod 2) (hv : v ∈ f.range) (i : I) : v (P i) = v i := by
    obtain ⟨w,rfl⟩ := hv
    have hw := w.property
    change T w.val - w.val = 0 at hw
    have he := congrArg (fun z : M => z.val (g • i)) (sub_eq_zero.mp hw)
    change w.val.val (g⁻¹ • (g • i)) = w.val.val (g • i) at he
    change w.val.val (g • i) = w.val.val i
    simpa only [inv_smul_smul] using he.symm
  exact Generated.mono hM
    (hdim.trans (finrank_le_div_four_of_semiregular_fixed P hp4 hp2 f.range hfix)) hgen

end Erdos1162.BinaryPermutationGeneration
