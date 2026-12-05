module

public import Erdos1162.BinaryPairAugmentationLayers
public import Erdos1162.CoinvariantBasisLifts
public import Erdos1162.ElementaryEightKernelBound
public import Erdos1162.ElementaryDegreeSixteenProfiles
public import Erdos1162.BinaryTwoGroupGeneration
public import Erdos1162.BinaryTransitiveGeneration
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Order bounds over a small inner top

For a transitive 2-group on eight points, pointwise products of two stable binary permutation
subspaces span the permutation module if their dimensions sum to more than eight. For nested pair
coordinates over eight inner blocks with transitive inner top and outer block kernel requiring four
or more normal generators, a uniform generator bound below four for stable inner permutation
subspaces bounds layer dimensions and group orders. When `U` is a 2-group and the inner top has
order at most sixteen, `small_inner_wide_orders` gives `|U| ≤ 2^19` and block-group order at most
`1024`.
-/

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv MulAction
open scoped BigOperators

namespace Erdos1162.BinaryPermutationGeneration

private abbrev V := Fin 8 → ZMod 2

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Every proper stable subspace of a transitive binary permutation module
has zero coordinate sum. -/
private theorem sum_eq_zero_of_proper_stable {G : Type} [Group G] [MulAction G (Fin 8)]
    [IsPretransitive G (Fin 8)] (hG : IsPGroup 2 G) {P : Submodule (ZMod 2) V}
    (hP : Stable G P) (hproper : P ≠ ⊤) (v : V) (hv : v ∈ P) :
    (∑ i, v i) = 0 := by
  classical
  let D := P.dualAnnihilator
  let : Finite (Module.Dual (ZMod 2) V) := Module.finite_of_finite (ZMod 2)
  have hd : D ≠ ⊥ := by
    intro he
    have hdual := Subspace.finrank_add_finrank_dualAnnihilator_eq P
    have hlt := Submodule.finrank_lt hproper
    change Module.finrank (ZMod 2) P + Module.finrank (ZMod 2) D =
      Module.finrank (ZMod 2) V at hdual
    rw [he,finrank_bot,add_zero] at hdual
    omega
  let : Nontrivial D := Submodule.nontrivial_iff_ne_bot.mpr hd
  let action (g : G) : D →ₗ[ZMod 2] D :=
    { toFun := fun f => ⟨f.val.comp (shift g⁻¹),
        (Submodule.mem_dualAnnihilator _).mpr fun x hx =>
          (Submodule.mem_dualAnnihilator _).mp f.property _ (hP _ _ hx)⟩
      map_add' := by intro f l; apply Subtype.ext; ext x; rfl
      map_smul' := by intro a f; apply Subtype.ext; ext x; rfl }
  let ρ : Representation (ZMod 2) G D :=
    { toFun := action
      map_one' := by
        apply LinearMap.ext
        intro f
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        change f.val (shift (1 : G)⁻¹ x) = f.val x
        have he : shift (1 : G)⁻¹ x = x := by ext j; simp
        rw [he]
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro f
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        change f.val (shift (g*h)⁻¹ x) = f.val (shift h⁻¹ (shift g⁻¹ x))
        apply congrArg f.val
        funext j
        simp only [shift_apply,inv_inv,mul_smul] }
  obtain ⟨f,hf,hfixed⟩ := exists_ne_zero_forall_apply_eq_self_of_isPGroup (V := D) hG ρ
  have hinv (g : G) (x : V) : f.val (shift g x) = f.val x := by
    have he := congrArg Subtype.val (hfixed g⁻¹)
    change f.val.comp (shift (g⁻¹)⁻¹) = f.val at he
    rw [inv_inv] at he
    exact LinearMap.congr_fun he x
  let δ (i : Fin 8) : V := Pi.single i 1
  have hcoeff (j : Fin 8) : f.val (δ j) = f.val (δ 0) := by
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G (0 : Fin 8) j
    have he : shift g (δ 0) = δ j := by
      ext i
      simp only [δ,shift_apply,Pi.single_apply,inv_smul_eq_iff,hg]
    rw [← he,hinv]
  have hform (x : V) : f.val x = (∑ i, x i) * f.val (δ 0) := by
    calc
      _ = ∑ i, f.val (x i • δ i) :=
        (congrArg f.val (pi_eq_sum_univ' x)).trans (map_sum f.val _ _)
      _ = _ := by simp only [map_smul,hcoeff,smul_eq_mul,Finset.sum_mul]
  have hn : f.val (δ 0) ≠ 0 := by
    intro he
    apply hf
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change f.val x = 0
    rw [hform,he,mul_zero]
  have hzero := (Submodule.mem_dualAnnihilator _).mp f.property v hv
  rw [hform] at hzero
  exact (mul_eq_zero.mp hzero).resolve_right hn

/-- Stable subspaces of the natural eight-point module whose dimensions sum
to more than eight span the whole module by pointwise products. -/
theorem pointwise_product_span_top_of_finrank_sum {G : Type} [Group G] [MulAction G (Fin 8)]
    [IsPretransitive G (Fin 8)] (hG : IsPGroup 2 G)
    {J S : Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    (hJ : Stable G J) (hS : Stable G S)
    (hdim : 8 < Module.finrank (ZMod 2) J + Module.finrank (ZMod 2) S) :
    Submodule.span (ZMod 2) {q | ∃ k ∈ J, ∃ s ∈ S, q = k*s} = ⊤ := by
  let P := Submodule.span (ZMod 2) {q | ∃ k ∈ J, ∃ s ∈ S, q = k*s}
  change P = ⊤
  by_contra hp
  have hs : Stable G P := by
    intro g
    have hle : P ≤ P.comap (shift g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,hk,s,hs,rfl⟩
      change shift g (k*s) ∈ P
      exact Submodule.subset_span ⟨_,hJ g k hk,_,hS g s hs,rfl⟩
    exact fun _ hx => hle hx
  let dot : V →ₗ[ZMod 2] Module.Dual (ZMod 2) V := dotProductBilin (ZMod 2) (ZMod 2)
  let f : J →ₗ[ZMod 2] S.dualAnnihilator :=
    (dot.comp J.subtype).codRestrict S.dualAnnihilator (by
      intro k
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro s hs'
      change dotProduct k.val s = 0
      exact sum_eq_zero_of_proper_stable hG hs hp _ (Submodule.subset_span
        ⟨k.val,k.property,s,hs',rfl⟩))
  have hinj : Function.Injective f := by
    intro k l he
    apply Subtype.ext
    apply dotProduct_eq
    intro x
    exact LinearMap.congr_fun (congrArg Subtype.val he) x
  have hle := f.finrank_le_finrank_of_injective hinj
  have htotal := Subspace.finrank_add_finrank_dualAnnihilator_eq S
  change Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) S.dualAnnihilator =
    Module.finrank (ZMod 2) V at htotal
  have h8 : Module.finrank (ZMod 2) V = 8 := by simp [V]
  rw [h8] at htotal
  omega

/-- An ordinary basis is also a generating tuple under the permutation action. -/
theorem generated_of_finrank_eight {G : Type} [Group G] [MulAction G (Fin 8)]
    (M : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (hM : Stable G M) :
    Generated G M (Module.finrank (ZMod 2) M) := by
  classical
  let b := Module.finBasis (ZMod 2) M
  let P := Submodule.span (ZMod 2) (Set.range fun gi : G × Fin (Module.finrank (ZMod 2) M) =>
    shift gi.1 (b gi.2).val)
  refine ⟨b,le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨⟨g,i⟩,rfl⟩
    exact hM g _ (b i).property
  · have hspan : Submodule.span (ZMod 2) (Set.range fun i => (b i).val) = M := by
      rw [show (fun i => (b i).val) = M.subtype ∘ b from rfl,Set.range_comp,
        ← Submodule.map_span,b.span_eq,Submodule.map_top,Submodule.range_subtype]
    have hle : Submodule.span (ZMod 2) (Set.range fun i => (b i).val) ≤ P := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨((1 : G),i),by ext j; simp⟩
    change M ≤ P
    exact hspan.ge.trans hle

/-- A transitive action generates the full permutation module from a delta function. -/
theorem generated_full_eight_one {G : Type} [Group G] [MulAction G (Fin 8)]
    [IsPretransitive G (Fin 8)] :
    Generated G (⊤ : Submodule (ZMod 2) (Fin 8 → ZMod 2)) 1 := by
  let a : Fin 1 → (⊤ : Submodule (ZMod 2) V) :=
    fun _ => ⟨Pi.single (0 : Fin 8) 1,Submodule.mem_top⟩
  let P := Submodule.span (ZMod 2) (Set.range fun gi : G × Fin 1 => shift gi.1 (a gi.2).val)
  refine ⟨a,top_unique ?_⟩
  have hd (i : Fin 8) : (Pi.single i 1 : V) ∈ P := by
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G (0 : Fin 8) i
    apply Submodule.subset_span
    refine ⟨(g,0),?_⟩
    funext j
    simp only [a,shift_apply,Pi.single_apply,inv_smul_eq_iff,hg]
  intro v _
  rw [pi_eq_sum_univ' v]
  exact P.sum_mem fun i _ => P.smul_mem _ (hd i)

end Erdos1162.BinaryPermutationGeneration

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration

variable {X I : Type} [Finite I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I) (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))
  [IsPretransitive E.blockPerm.range (Fin 8)]

/-- A rank-four outer flip space forces joint dimension bounds for the
original pair layers over a small inner top. -/
theorem small_inner_wide_layer_dimensions (hH : IsPGroup 2 E.blockPerm.range)
    (hwide : 4 ≤ normalGenerationNumber F.blockKernel) {c : ℕ} (hc : c < 4)
    (hcap : ∀ M : Submodule (ZMod 2) (Fin 8 → ZMod 2),
      Stable E.blockPerm.range M → Generated E.blockPerm.range M c) :
    let J := E.normalSpace E.blockKernel le_rfl
    let W := F.normalSpace F.blockKernel le_rfl
    Module.finrank (ZMod 2) J + 4 ≤ 8 + c ∧
      Module.finrank (ZMod 2) J + Module.finrank (ZMod 2) W ≤ 16 ∧
      (c ≤ 2 → Module.finrank (ZMod 2) J + Module.finrank (ZMod 2) W ≤ 15) := by
  let J := E.normalSpace E.blockKernel le_rfl
  let W := F.normalSpace F.blockKernel le_rfl
  let S := E.pairSumLayer W
  let L := E.pairConstantLayer W
  have hJ : Stable E.blockPerm.range J := E.normalSpace_stable E.blockKernel le_rfl
  have hW : Stable F.blockPerm.range W := F.normalSpace_stable F.blockKernel le_rfl
  have hS : Stable E.blockPerm.range S := E.pairSumLayer_stable hW
  have hL : Stable E.blockPerm.range L := E.pairConstantLayer_stable hW
  have hgenS := hcap S hS
  have hgenL := hcap L hL
  have hsDim : 4 ≤ Module.finrank (ZMod 2) S + c := hwide.trans <|
    F.normalGen_le_of_top_module_seeds F.blockKernel le_rfl <|
      E.generated_of_pair_layers W hW (generated_of_finrank_eight S hS) hgenL
  have hdim : Module.finrank (ZMod 2) J + Module.finrank (ZMod 2) S ≤ 8 := by
    by_contra! h
    have hp : Submodule.span (ZMod 2) (E.pairProducts W) = ⊤ :=
      pointwise_product_span_top_of_finrank_sum hH hJ hS h
    have hgen := E.generated_of_pair_layers_with_products W hW (a := c) (b := 0)
      hgenS ⟨Fin.elim0,(show L ≤ Submodule.span (ZMod 2) (E.pairProducts W) from hp.symm ▸ le_top).trans
        le_sup_right⟩
    have hsmall := F.normalGen_le_of_top_module_seeds F.blockKernel le_rfl
      (by simpa only [Nat.add_zero] using hgen : Generated F.blockPerm.range W c)
    omega
  have hWdim := E.finrank_eq_pairSumLayer_add_pairConstantLayer W
  change Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) S +
    Module.finrank (ZMod 2) L at hWdim
  change Module.finrank (ZMod 2) J + 4 ≤ 8 + c ∧
    Module.finrank (ZMod 2) J + Module.finrank (ZMod 2) W ≤ 16 ∧
    (c ≤ 2 → Module.finrank (ZMod 2) J + Module.finrank (ZMod 2) W ≤ 15)
  have h8 : Module.finrank (ZMod 2) (Fin 8 → ZMod 2) = 8 := by simp
  have hLdim := Submodule.finrank_le L
  rw [h8] at hLdim
  refine ⟨by omega,by omega,?_⟩
  intro hc'
  have hproper : L ≠ ⊤ := by
    intro h
    have hgen : Generated E.blockPerm.range L 1 := h.symm ▸ generated_full_eight_one
    have hsmall := F.normalGen_le_of_top_module_seeds F.blockKernel le_rfl
      (E.generated_of_pair_layers W hW hgenS hgen)
    omega
  have hLt := Submodule.finrank_lt hproper
  rw [h8] at hLt
  omega

/-- The two original pair-frame cardinality factorizations turn the joint
dimension bounds into bounds on the actual top and source orders. -/
theorem small_inner_wide_cards [Finite X] (hH : IsPGroup 2 E.blockPerm.range)
    (hwide : 4 ≤ normalGenerationNumber F.blockKernel) {c : ℕ} (hc : c < 4)
    (hcap : ∀ M : Submodule (ZMod 2) (Fin 8 → ZMod 2),
      Stable E.blockPerm.range M → Generated E.blockPerm.range M c) :
    Nat.card F.blockPerm.range ≤ 2^(4+c) * Nat.card E.blockPerm.range ∧
      Nat.card U ≤ 2^16 * Nat.card E.blockPerm.range ∧
      (c ≤ 2 → Nat.card U ≤ 2^15 * Nat.card E.blockPerm.range) := by
  let J := E.normalSpace E.blockKernel le_rfl
  let W := F.normalSpace F.blockKernel le_rfl
  rcases F.small_inner_wide_layer_dimensions E hH hwide hc hcap with ⟨hj,hjoint,hstrict⟩
  change Module.finrank (ZMod 2) J + 4 ≤ 8+c at hj
  change Module.finrank (ZMod 2) J + Module.finrank (ZMod 2) W ≤ 16 at hjoint
  have hcJ : Nat.card E.blockKernel = 2^Module.finrank (ZMod 2) J := by
    rw [← E.card_normalSpace_eq E.blockKernel le_rfl]
    simpa only [Nat.card_zmod] using Module.natCard_eq_pow_finrank (K := ZMod 2) (V := J)
  have hcW : Nat.card F.blockKernel = 2^Module.finrank (ZMod 2) W := by
    rw [← F.card_normalSpace_eq F.blockKernel le_rfl]
    simpa only [Nat.card_zmod] using Module.natCard_eq_pow_finrank (K := ZMod 2) (V := W)
  have ht : Nat.card F.blockPerm.range =
      2^Module.finrank (ZMod 2) J * Nat.card E.blockPerm.range := by
    rw [← hcJ,Subgroup.card_ker_mul_card_range]
  have hU : Nat.card U =
      2^(Module.finrank (ZMod 2) J + Module.finrank (ZMod 2) W) * Nat.card E.blockPerm.range := by
    calc
      Nat.card U = Nat.card F.blockKernel * Nat.card F.blockPerm.range :=
        (Subgroup.card_ker_mul_card_range F.blockPerm).symm
      _ = _ := by rw [hcW,ht,pow_add]; ac_rfl
  refine ⟨?_,?_,?_⟩
  · rw [ht]
    exact Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide +kernel : 0 < (2 : ℕ)) (by omega))
  · rw [hU]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide +kernel : 0 < (2 : ℕ)) hjoint)
  · intro hc'
    rw [hU]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide +kernel : 0 < (2 : ℕ)) (hstrict hc'))

/-- At inner top order at most sixteen, the head-four outer kernel gives
the order bounds in both the elementary and nonelementary branches. -/
theorem small_inner_wide_orders [Finite X] (hU : IsPGroup 2 U)
    (hwide : 4 ≤ normalGenerationNumber F.blockKernel) (hsmall : Nat.card E.blockPerm.range ≤ 16) :
    Nat.card F.blockPerm.range ≤ 1024 ∧ Nat.card U ≤ 2^19 := by
  have hT := hU.of_surjective F.blockPerm.rangeRestrict F.blockPerm.rangeRestrict_surjective
  have hH := hT.of_surjective E.blockPerm.rangeRestrict E.blockPerm.rangeRestrict_surjective
  by_cases hsq : ∀ t : F.blockPerm.range, (E.blockPerm t)^2 = 1
  · have hcap (M : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (hM : Stable E.blockPerm.range M) :
        Generated E.blockPerm.range M 3 := by
      exact Generated.mono hM (by decide +kernel : Nat.choose 3 (3/2) ≤ 3)
        (generated_choose_half_of_isPGroup hH 3
          (by rw [Nat.card_fin]; decide +kernel : Nat.card (Fin 8) = 2^3) hM)
    have hcard := E.card_top_eq_eight_of_elementary hsq
    obtain ⟨ht,hUcard,_⟩ := F.small_inner_wide_cards E hH hwide (by decide +kernel) hcap
    rw [hcard] at ht hUcard
    exact ⟨ht,hUcard⟩
  · obtain ⟨t,ht⟩ := not_forall.mp hsq
    let s := E.blockPerm.rangeRestrict t
    have hmove : ∃ (g : E.blockPerm.range) (i : Fin 8), g^2 • i ≠ i := by
      refine ⟨s,?_⟩
      by_contra! h
      apply ht
      apply Equiv.ext
      intro i
      exact h i
    have hcap (M : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (hM : Stable E.blockPerm.range M) :
        Generated E.blockPerm.range M 2 := by
      obtain ⟨g,i,hi⟩ := hmove
      simpa only [Nat.card_fin,show (8 : ℕ)/4 = 2 by decide +kernel] using
        generated_le_quarter_of_isPGroup hH hi M hM
    obtain ⟨ht,_,hUcard⟩ := F.small_inner_wide_cards E hH hwide (by decide +kernel) hcap
    exact ⟨ht.trans (Nat.mul_le_mul_left _ hsmall),
      (hUcard (by decide +kernel)).trans (Nat.mul_le_mul_left _ hsmall)⟩

end Erdos1162.CyclicBlockCoordinates
