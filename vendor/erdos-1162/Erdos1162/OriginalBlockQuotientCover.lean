module

public import Erdos1162.ImprimitiveEmbedding
public import Erdos1162.MinimalNormalSubgroup
public import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer
public import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Quotient covers from original block systems

Suppose `U ≤ S_{v+2}` acts transitively on a system of at least two blocks, each of size at least
two. If the group induced by a block stabilizer on its block has a transitive normal subgroup
isomorphic to a positive power of a centerless simple group `S`, then
`original_block_quotient_cover` gives `E ⊴ U` isomorphic to a possibly trivial power of `S` and a
subgroup of `S_v` mapping onto `U ⧸ E`. The construction uses `subdirect_simple_power`,
`compression_kernel_simple_power` and `stabilizer_quotient_cover`.
-/

@[expose] public section

noncomputable section

open scoped Classical
namespace Erdos1162
universe u
local instance normalOfCoordinateLabel {G : Type*} [Group G] (N : {K : Subgroup G // K.Normal}) : N.val.Normal := N.property
/-- A faithful family of simple coordinate maps with trivial or full images
determines a direct product indexed by the distinct full coordinate kernels. -/
theorem subdirect_simple_power {F S I : Type u} [Group F] [Finite F]
    [Group S] [IsSimpleGroup S] [Finite I]
    (hcenter : ∀ x : S, (∀ y : S, x*y = y*x) → x = 1)
    (p : I → F →* S) (hinj : Function.Injective (fun x i => p i x))
    (hfull : ∀ i, Function.Surjective (p i) ∨ ∀ x, p i x = 1) :
    ∃ n : ℕ, Nonempty (F ≃* (Fin n → S)) := by
  classical
  let : Fintype {K : Subgroup F // K.Normal} := Fintype.ofFinite _
  let s : Finset {K : Subgroup F // K.Normal} := Finset.univ.filter
    fun K => ∃ i, Function.Surjective (p i) ∧ (p i).ker = K.val
  have hs (K : {K : Subgroup F // K.Normal}) (hK : K ∈ s) :
      Nonempty ((F ⧸ K.val) ≃* S) := by
    obtain ⟨i,hi,he⟩ := (Finset.mem_filter.mp hK).2
    rcases K with ⟨K,hK⟩
    change (p i).ker = K at he
    subst K
    exact ⟨QuotientGroup.quotientKerEquivOfSurjective (p i) hi⟩
  have hsimple : ∀ K ∈ s, IsSimpleGroup (F ⧸ K.val) :=
    fun K hK => (hs K hK).some.isSimpleGroup
  have hZ : ∀ K ∈ s, IsCenterless (F ⧸ K.val) := by
    intro K hK
    refine isCenterless_iff.mpr fun x hx => ?_
    let f := (hs K hK).some
    apply f.injective
    rw [map_one]
    apply hcenter
    intro y
    obtain ⟨z,rfl⟩ := f.surjective y
    rw [← map_mul,← map_mul,(hx z).eq]
  let ρ : F →* ((K : s) → F ⧸ K.val.val) :=
    MonoidHom.pi fun K : s => QuotientGroup.mk' K.val.val
  have : ∀ K : s, IsSimpleGroup (F ⧸ K.val.val) := fun K => hsimple K.val K.property
  have : ∀ K : s, IsCenterless (F ⧸ K.val.val) := fun K => hZ K.val K.property
  have hρsurj : Function.Surjective ρ :=
    pi_mk'_surjective (K := fun K : s => K.val.val) fun _ _ h => Subtype.ext (Subtype.ext h)
  have hρinj : Function.Injective ρ := by
    apply ρ.ker_eq_bot_iff.mp
    apply le_antisymm _ bot_le
    intro x hx
    apply hinj
    funext i
    change p i x = p i 1
    rw [map_one]
    rcases hfull i with hi | htriv
    · let K : {N : Subgroup F // N.Normal} := ⟨(p i).ker,inferInstance⟩
      have hK : K ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,rfl⟩
      have h := congrFun (show ρ x = 1 from hx) ⟨K,hK⟩
      exact (QuotientGroup.eq_one_iff x).mp (show (x : F ⧸ (p i).ker) = 1 from h)
    · exact htriv x
  exact ⟨Fintype.card s,⟨((MulEquiv.ofBijective ρ ⟨hρinj,hρsurj⟩).trans
    (MulEquiv.piCongrRight fun K => (hs K.val K.property).some)).trans
    (MulEquiv.arrowCongr (Fintype.equivFin s) (MulEquiv.refl S))⟩⟩

/-- info: 'Erdos1162.subdirect_simple_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms subdirect_simple_power

end Erdos1162

namespace Erdos1162
open WreathProduct
theorem compression_kernel_simple_power {A P T Q I : Type} [Group A] [Finite A]
    [Group P] [Group T] [Group Q] [MulAction Q I] [Finite I]
    (ρ : A →* WreathProduct P Q I) (hρ : Function.Injective ρ)
    (hf : WreathProduct.SurjectiveOnBlockStabilizers ρ) (φ : P →* T)
    (D : DirectPowerDecomposition φ.ker) :
    ∃ n : ℕ, Nonempty (((WreathProduct.map φ).comp ρ).ker ≃* (Fin n → D.T)) := by
  classical
  let f := WreathProduct.kernelCoordinate ρ φ
  let e (j : Fin D.n) : φ.ker →* D.T :=
    (Pi.evalMonoidHom _ j).comp D.equiv.toMonoidHom
  have he (j) : Function.Surjective (e j) := fun s =>
    ⟨D.equiv.symm (fun _ => s),by simp [e]⟩
  let p (ij : I × Fin D.n) := (e ij.2).comp (f ij.1)
  apply subdirect_simple_power (isCenterless_iff.mp D.isCenterless) p
  · intro x y h
    apply WreathProduct.pi_kernelCoordinate_injective hρ φ
    funext i
    apply D.equiv.injective
    funext j
    exact congrFun h (i,j)
  · intro ⟨i,j⟩
    have hnormal : (p (i,j)).range.Normal := by
      change ((e j).comp (f i)).range.Normal
      rw [MonoidHom.range_comp]
      exact Subgroup.Normal.map (hf.normal_range_kernelCoordinate φ i) _ (he j)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (p (i,j)).range with h | h
    · right
      intro x
      exact Subgroup.mem_bot.mp (h ▸ (show p (i,j) x ∈ (p (i,j)).range from ⟨x,rfl⟩))
    · exact Or.inl (MonoidHom.range_eq_top.mp h)
end Erdos1162

namespace Erdos1162
open Equiv MulAction WreathProduct LabelledBlockSystem
open scoped Pointwise
theorem stabilizer_quotient_cover {P X : Type} [Group P] [Finite X]
    [MulAction P X] [FaithfulSMul P X] (M : Subgroup P) [M.Normal]
    [IsPretransitive M X] (x : X) :
    ∃ C : Subgroup (Perm (Fin (Nat.card X - 1))),
      ∃ f : C →* P ⧸ M, Function.Surjective f := by
  classical
  let H := stabilizer P x
  let Y := SubMulAction.ofStabilizer P x
  let : FaithfulSMul H Y := by
    constructor
    intro a b h
    apply Subtype.ext
    apply eq_of_smul_eq_smul (α := X)
    intro z
    by_cases hz : z=x
    · subst z
      exact a.property.trans b.property.symm
    · exact congrArg Subtype.val (h ⟨z,hz⟩)
  let e := Finite.equivFinOfCardEq (SubMulAction.nat_card_ofStabilizer_eq P x)
  let j := e.permCongrHom.toMonoidHom.comp (toPermHom H Y)
  have hj : Function.Injective j := e.permCongrHom.injective.comp toPerm_injective
  let q := (QuotientGroup.mk' M).comp H.subtype
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective M y
    obtain ⟨m,hm⟩ := exists_smul_eq M (g • x) x
    have ht : (m : P) * g ∈ H := by
      change ((m : P) * g) • x = x
      rw [mul_smul]
      exact hm
    refine ⟨⟨_,ht⟩,?_⟩
    change QuotientGroup.mk' M ((m : P)*g) = _
    have hm1 : QuotientGroup.mk' M (m : P) = 1 := (QuotientGroup.eq_one_iff _).mpr m.property
    rw [map_mul,hm1,one_mul]
  exact ⟨j.range,q.comp (MonoidHom.ofInjective hj).symm.toMonoidHom,
    hq.comp (MonoidHom.ofInjective hj).symm.surjective⟩

private theorem cover_pullback {W Z T V : Type} [Group W] [Group Z] [Group T] [Group V]
    (p : W →* Z) (hp : Function.Surjective p) (i : T →* Z) (hi : Function.Injective i)
    (e : W →* V) (he : Function.Injective e) :
    ∃ C : Subgroup V, ∃ f : C →* T, Function.Surjective f := by
  let A := i.range.comap p
  let q := (p.comp A.subtype).codRestrict i.range (fun a => a.property)
  have hq : Function.Surjective q := by
    intro z
    obtain ⟨w,hw⟩ := hp z.val
    exact ⟨⟨w,show p w ∈ i.range from hw ▸ z.property⟩,Subtype.ext hw⟩
  let j := e.comp A.subtype
  have hj : Function.Injective j := he.comp Subtype.val_injective
  let t := (MonoidHom.ofInjective hi).symm
  let s := (MonoidHom.ofInjective hj).symm
  exact ⟨j.range,t.toMonoidHom.comp (q.comp s.toMonoidHom),
    t.surjective.comp (hq.comp s.surjective)⟩

/-- An actual original block system with a transitive semisimple local normal
subgroup yields a quotient cover saving at least two labels. -/
theorem original_block_quotient_cover {v : ℕ} {X : Type} [Finite X]
    (U : Subgroup (Perm (Fin (v+2)))) [MulAction U X] [IsPretransitive U X]
    (b : Fin (v+2) → X) (hb : ∀ (a : U) y, b (a • y) = a • b y) (x₀ : X)
    (hr : 2 ≤ Nat.card (b ⁻¹' {x₀})) (hs : 2 ≤ Nat.card X)
    (S : Subgroup (inducedGroup (stabilizer U (b ⁻¹' {x₀})) (b ⁻¹' {x₀}))) [S.Normal]
    [IsPretransitive S (b ⁻¹' {x₀})]
    (D : DirectPowerDecomposition S) :
    ∃ (E : Subgroup U) (_ : E.Normal), (∃ n, Nonempty (E ≃* (Fin n → D.T))) ∧
      ∃ C : Subgroup (Perm (Fin v)), ∃ f : C →* U ⧸ E, Function.Surjective f := by
  classical
  let d := Nat.card (b ⁻¹' {x₀}) - 1
  obtain ⟨P,p,hp⟩ := stabilizer_quotient_cover S (Classical.choice (Nat.card_pos_iff.mp (zero_lt_two.trans_le hr)).1)
  have hu : 0 < d := Nat.sub_pos_of_lt hr
  let : Fintype X := Fintype.ofFinite _
  let : Nonempty X := ⟨x₀⟩
  let φ := QuotientGroup.mk' S
  let L := ofBlockMap ⟨b, hb⟩ x₀
  obtain ⟨g⟩ : Nonempty (Transversal U L.baseLabel) := inferInstance
  let ρ := L.imprimitiveEmbedding g
  have hρ := L.imprimitiveEmbedding_injective g
  have hfull := L.surjectiveOnBlockStabilizers_imprimitiveEmbedding g
  let E := ((WreathProduct.map φ).comp ρ).ker
  have heq : φ.ker = S := QuotientGroup.ker_mk' S
  let K : DirectPowerDecomposition φ.ker :=
    { T := D.T, n := D.n, n_pos := D.n_pos, equiv := (MulEquiv.subgroupCongr heq).trans D.equiv }
  refine ⟨E,inferInstance,compression_kernel_simple_power ρ hρ hfull φ K,?_⟩
  let π := WreathProduct.map (Q := inducedGroup U X) (I := X) p
  have hπ : Function.Surjective π := by
    intro z
    choose t ht using fun i => hp (z.left i)
    refine ⟨⟨t,z.right⟩,?_⟩
    ext i <;> first | exact ht i | rfl
  have hprod : Nat.card (b ⁻¹' {x₀}) * Nat.card X = v+2 := by
    have h := Nat.card_congr (L.pointEquiv g)
    rw [Nat.card_prod,Nat.card_fin] at h
    exact h
  have hdeg : d*Fintype.card X ≤ v := by
    rw [← Nat.card_eq_fintype_card]
    have h : d+1 = Nat.card (b ⁻¹' {x₀}) := Nat.sub_add_cancel (one_le_two.trans hr)
    rw [← h,Nat.add_mul,one_mul] at hprod
    omega
  let a := toPermOfNumbering P (inducedGroup U X) d (Fintype.equivFin X)
  let e := Perm.viaEmbeddingHom (Fin.castLEEmb hdeg)
  exact cover_pullback π hπ (QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ))
    (QuotientGroup.kerLift_injective ((WreathProduct.map φ).comp ρ)) (e.comp a)
    ((Perm.viaEmbeddingHom_injective _).comp
      (toPermOfNumbering_injective hu (Fintype.equivFin X)))

end Erdos1162

/-- info: 'Erdos1162.original_block_quotient_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.original_block_quotient_cover
