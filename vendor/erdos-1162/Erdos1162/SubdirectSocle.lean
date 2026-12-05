module

public import Erdos1162.SocleLength
public import Erdos1162.SolubleSocle

/-!
# The socle of a subdirect product

Let `I` be finite, let `(F_i)_{i ∈ I}` be soluble groups, and let `φ : G → ∏_i F_i` be a subdirect
embedding: `φ` is injective and each coordinate `φ_i : G → F_i` is surjective. Then
`Soc(G) = {g ∈ G : φ_i(g) ∈ Soc(F_i) for all i}`. The inclusion `⊆` holds because each `φ_i` maps
the socle into the socle. For `⊇`, the right side `X` is an abelian normal subgroup, and
`x⁺ ↦ (φ_i(x)⁺)_i` embeds its conjugation module into the product of the conjugation modules
`M_{F_i}(Soc F_i)`, made into modules over `ℤG` through `φ_i`; these stay semisimple because `φ_i`
is surjective, so `M_G(X)` is semisimple and `X ≤ Soc(G)`.

Consequently `φ` induces a subdirect embedding of `G / Soc(G)` into `∏_i F_i / Soc(F_i)`, and by
induction a bound `sl(F_i) ≤ L` for every `i` gives `sl(G) ≤ L`.
-/

@[expose] public section

open scoped IsMulCommutative

universe u v

namespace Erdos1162

section Representation

variable {G H V W : Type*} [Group G] [Group H] [AddCommGroup V] [AddCommGroup W]

/-- For `f : G → H` and a representation `ρ` of `H`, the identity map from the module of the
restriction `ρ ∘ f` over `ℤG` to the module of `ρ` over `ℤH` is semilinear along the map
`ℤG → ℤH` of group rings induced by `f`. -/
private def asModuleCompSemilinearMap (ρ : Representation ℤ H V) (f : G →* H) :
    Representation.asModule (ρ.comp f) →ₛₗ[MonoidAlgebra.mapDomainRingHom ℤ f] ρ.asModule where
  toFun v := v
  map_add' _ _ := rfl
  map_smul' r v := by
    induction r using MonoidAlgebra.induction_linear with
    | zero =>
      exact (zero_smul _ v).trans ((zero_smul _ (show ρ.asModule from v)).symm.trans
        (congrArg (fun s => s • (show ρ.asModule from v)) (map_zero _).symm))
    | add a b ha hb =>
      exact (add_smul a b v).trans ((congrArg₂ (· + ·) ha hb).trans
        ((add_smul _ _ (show ρ.asModule from v)).symm.trans
          (congrArg (fun s => s • (show ρ.asModule from v)) (map_add _ a b).symm)))
    | single g a =>
      exact (Representation.single_smul (ρ.comp f) a g v).trans
        ((Representation.single_smul ρ a (f g) v).symm.trans
          (congrArg (fun s => s • (show ρ.asModule from v))
            (MonoidAlgebra.mapDomain_single (f := f) (a := g) (r := a)).symm))

/-- Restricting a representation along a surjective homomorphism keeps its module over the group
ring semisimple. -/
private theorem isSemisimpleModule_asModule_comp (ρ : Representation ℤ H V) (f : G →* H)
    (hf : Function.Surjective f) (hρ : IsSemisimpleModule (MonoidAlgebra ℤ H) ρ.asModule) :
    IsSemisimpleModule (MonoidAlgebra ℤ G) (Representation.asModule (ρ.comp f)) := by
  have : RingHomSurjective (MonoidAlgebra.mapDomainRingHom ℤ f) := ⟨fun y => by
    induction y using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add a b ha hb =>
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      exact ⟨x + y, map_add _ x y⟩
    | single h a =>
      obtain ⟨g, rfl⟩ := hf h
      exact ⟨MonoidAlgebra.single g a, MonoidAlgebra.mapDomain_single⟩⟩
  exact (LinearMap.isSemisimpleModule_iff_of_bijective (asModuleCompSemilinearMap ρ f)
    Function.bijective_id).mpr hρ

/-- An additive map between two representations of `G` over `ℤ` that commutes with the action of
every element of `G` is linear over the group ring `ℤG`. -/
private def asModuleLinearMap (ρ : Representation ℤ G V) (σ : Representation ℤ G W) (f : V →+ W)
    (hf : ∀ g v, f (ρ g v) = σ g (f v)) : ρ.asModule →ₗ[MonoidAlgebra ℤ G] σ.asModule where
  toFun := f
  map_add' := f.map_add
  map_smul' r v := by
    induction r using MonoidAlgebra.induction_linear with
    | zero =>
      exact (congrArg f (zero_smul _ v)).trans
        (f.map_zero.trans (zero_smul (A := σ.asModule) _ (f v)).symm)
    | add a b ha hb =>
      exact (congrArg f (add_smul a b v)).trans ((f.map_add _ _).trans
        ((congrArg₂ (· + ·) ha hb).trans (add_smul (M := σ.asModule) a b (f v)).symm))
    | single g a =>
      exact (congrArg f (Representation.single_smul ρ a g v)).trans ((map_zsmul f a _).trans
        ((congrArg (a • ·) (hf g _)).trans (Representation.single_smul σ a g (f v)).symm))

end Representation

section Subdirect

variable {G : Type*} [Group G] {ι : Type*} [Finite ι] {F : ι → Type*} [∀ i, Group (F i)]
  [∀ i, Group.IsSolvable (F i)]

/-- The socle of a subdirect product of finitely many soluble groups: if `φ : G → ∏_i F_i` is
injective with surjective coordinates, then `Soc(G) = {g : φ_i(g) ∈ Soc(F_i) for all i}`. -/
theorem socle_eq_comap_pi (φ : G →* ∀ i, F i) (hφ : Function.Injective φ)
    (hφi : ∀ i, Function.Surjective fun g => φ g i) :
    socle G = (Subgroup.pi Set.univ fun i => socle (F i)).comap φ := by
  set X := (Subgroup.pi Set.univ fun i => socle (F i)).comap φ
  have hmem {g : G} : g ∈ X ↔ ∀ i, φ g i ∈ socle (F i) := by
    simp [X, Subgroup.mem_pi]
  let φi (i : ι) : G →* F i := (Pi.evalMonoidHom F i).comp φ
  have hφi' (i : ι) : Function.Surjective (φi i) := hφi i
  refine le_antisymm (socle_le fun M hM g hg => hmem.mpr fun i => ?_) ?_
  · exact map_socle_le_socle (hφi' i) ⟨g, hM.le_socle hg, rfl⟩
  have : X.Normal := ⟨fun g hg x => hmem.mpr fun i => by
    simpa using (normal_socle (F i)).conj_mem _ (hmem.mp hg i) (φ x i)⟩
  have : IsMulCommutative X := by
    refine isMulCommutative_iff.mpr fun a b => Subtype.ext (hφ (funext fun i => ?_))
    have h := congrArg Subtype.val
      (mul_comm' (⟨φ a i, hmem.mp a.2 i⟩ : socle (F i)) ⟨φ b i, hmem.mp b.2 i⟩)
    simpa using h
  let ρ (i : ι) : Representation ℤ G (Additive (socle (F i))) :=
    (conjugationRepresentation (socle (F i))).comp (φi i)
  have hρ (i : ι) : IsSemisimpleModule (MonoidAlgebra ℤ G) (ρ i).asModule :=
    isSemisimpleModule_asModule_comp _ _ (hφi' i)
      (isSemisimpleModule_conjugationModule_socle (F i))
  let c (i : ι) : X →* socle (F i) :=
    ((φi i).comp X.subtype).codRestrict (socle (F i)) fun x => hmem.mp x.2 i
  have hc (i : ι) (g : G) (v : Additive X) :
      (c i).toAdditive (conjugationRepresentation X g v) = ρ i g ((c i).toAdditive v) := by
    refine Additive.toMul.injective (Subtype.ext ?_)
    change φ ((((conjugationRepresentation X) g v).toMul : X) : G) i =
      ((((conjugationRepresentation (socle (F i))) (φ g i) ((c i).toAdditive v)).toMul :
        socle (F i)) : F i)
    rw [coe_toMul_conjugationRepresentation_apply, coe_toMul_conjugationRepresentation_apply,
      map_mul, map_mul, map_inv]
    rfl
  let L : (conjugationRepresentation X).asModule →ₗ[MonoidAlgebra ℤ G] ∀ i, (ρ i).asModule :=
    LinearMap.pi fun i => asModuleLinearMap _ _ (c i).toAdditive (hc i)
  have hL : Function.Injective L := by
    intro x y hxy
    refine ConjugationModule.of.symm.injective (Subtype.ext (hφ (funext fun i => ?_)))
    exact congrArg (fun w : Additive (socle (F i)) => ((w.toMul : socle (F i)) : F i))
      (congrFun hxy i)
  have : IsSemisimpleModule (MonoidAlgebra ℤ G) (ConjugationModule X) :=
    IsSemisimpleModule.of_injective L hL
  exact ConjugationModule.le_socle X

/-- An element of a subdirect product of finitely many soluble groups lies in the socle exactly
when each of its coordinates lies in the socle of its factor. -/
theorem mem_socle_iff_of_subdirect (φ : G →* ∀ i, F i) (hφ : Function.Injective φ)
    (hφi : ∀ i, Function.Surjective fun g => φ g i) {g : G} :
    g ∈ socle G ↔ ∀ i, φ g i ∈ socle (F i) := by
  rw [socle_eq_comap_pi φ hφ hφi]
  simp [Subgroup.mem_pi]

end Subdirect

/-- Socle length of a subdirect product: if `φ : G → ∏_i F_i` is injective with surjective
coordinates, `I` is finite, each `F_i` is soluble and `sl(F_i) ≤ L` for every `i`, then
`sl(G) ≤ L`. -/
theorem HasSocleLengthAtMost.of_subdirect {G : Type u} [Group G] {ι : Type*} [Finite ι]
    {F : ι → Type v} [∀ i, Group (F i)] [∀ i, Group.IsSolvable (F i)] (φ : G →* ∀ i, F i)
    (hφ : Function.Injective φ) (hφi : ∀ i, Function.Surjective fun g => φ g i) {L : ℕ}
    (h : ∀ i, HasSocleLengthAtMost (F i) L) : HasSocleLengthAtMost G L := by
  induction L generalizing G F with
  | zero =>
    have (i : ι) : Subsingleton (F i) := h i
    exact ⟨fun a b => hφ (Subsingleton.elim _ _)⟩
  | succ L ih =>
    let ψ : G →* ∀ i, F i ⧸ socle (F i) :=
      MonoidHom.pi fun i => (QuotientGroup.mk' (socle (F i))).comp ((Pi.evalMonoidHom F i).comp φ)
    have hψ {g : G} : ψ g = 1 ↔ g ∈ socle G := by
      rw [mem_socle_iff_of_subdirect φ hφ hφi, funext_iff]
      simp [ψ, QuotientGroup.eq_one_iff]
    let φ' : G ⧸ socle G →* ∀ i, F i ⧸ socle (F i) :=
      QuotientGroup.lift (socle G) ψ fun g hg => hψ.mpr hg
    refine hasSocleLengthAtMost_succ_iff.mpr
      (ih φ' ?_ ?_ fun i => hasSocleLengthAtMost_succ_iff.mp (h i))
    · refine (injective_iff_map_eq_one φ').mpr fun q hq => ?_
      induction q using QuotientGroup.induction_on with
      | H g => exact (QuotientGroup.eq_one_iff g).mpr (hψ.mp hq)
    · intro i y
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨g, rfl⟩ := hφi i z
      exact ⟨g, rfl⟩

end Erdos1162
