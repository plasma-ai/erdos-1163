module

public import Erdos1162.NumberedGroup
public import Erdos1162.MinimalBlock
public import Erdos1162.RelativeWreathCensus

/-!
# Numbered wreath charts for minimal block systems

Isomorphisms of the base and top groups together with an equivariant bijection of block labels
induce the wreath product isomorphism `relabelEquiv`. For a minimal block of a transitive `U ≤ S_w`,
`exists_locallyFull_fin_wreath_chart` gives a subgroup `L` of the wreath product of the numbered
block component and block top, with full top image, full local image on block stabilizers and the
same rank as `U`. Under a suitable numbering, `numberedWreathPermHom` maps `L` onto `U`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

namespace WreathProduct

/-- Pulling a top translate back along an equivariant relabelling of the blocks. -/
private theorem symm_smul_of_equivariant {Q Q' I I' : Type*} [Group Q] [Group Q']
    [MulAction Q I] [MulAction Q' I'] (eQ : Q ≃* Q') (eI : I ≃ I')
    (hQ : ∀ q i, eI (q • i) = eQ q • eI i) (q : Q) (j : I') :
    eI.symm (eQ q • j) = q • eI.symm j :=
  eI.injective (by rw [Equiv.apply_symm_apply, hQ, Equiv.apply_symm_apply])

variable {D D' Q Q' I I' : Type*} [Group D] [Group D'] [Group Q] [Group Q']
variable [MulAction Q I] [MulAction Q' I'] (eD : D ≃* D') (eQ : Q ≃* Q') (eI : I ≃ I')
variable (hQ : ∀ q i, eI (q • i) = eQ q • eI i)

/-- Isomorphic base groups and an equivariant relabelling of the blocks give
isomorphic wreath products. -/
def relabelEquiv : WreathProduct D Q I ≃* WreathProduct D' Q' I' where
  toFun w := ⟨fun j ↦ eD (w.left (eI.symm j)), eQ w.right⟩
  invFun w := ⟨fun i ↦ eD.symm (w.left (eI i)), eQ.symm w.right⟩
  left_inv w := SemidirectProduct.ext (funext fun i ↦ by simp) (eQ.symm_apply_apply w.right)
  right_inv w := SemidirectProduct.ext (funext fun j ↦ by simp) (eQ.apply_symm_apply w.right)
  map_mul' v w := by
    refine SemidirectProduct.ext (funext fun j ↦ ?_) (map_mul eQ v.right w.right)
    simp only [WreathProduct.mul_left_apply, map_mul, ← map_inv eQ,
      symm_smul_of_equivariant eQ eI hQ]

theorem prodCongr_smul_relabelEquiv {Y Y' : Type*} [MulAction D Y] [MulAction D' Y']
    (eY : Y ≃ Y') (hD : ∀ d y, eY (d • y) = eD d • eY y)
    (w : WreathProduct D Q I) (q : Y × I) :
    Equiv.prodCongr eY eI (w • q) = relabelEquiv eD eQ eI hQ w • Equiv.prodCongr eY eI q := by
  obtain ⟨y, i⟩ := q
  refine Prod.ext ?_ (hQ w.right i)
  simp [relabelEquiv, ← hQ, hD]

end WreathProduct

/-- The numbered permutation homomorphism `W(B, T, [s]) →* S_w` of `B ≤ S_r` and `T ≤ S_s`:
the imprimitive action on `[r] × [s]`, numbered by `ε`, so `x` sends `n` to `ε⁻¹ (x • ε n)`. -/
def numberedWreathPermHom {r s w : ℕ} (B : Subgroup (Perm (Fin r))) (T : Subgroup (Perm (Fin s)))
    (ε : Fin w ≃ Fin r × Fin s) : WreathProduct B T (Fin s) →* Perm (Fin w) :=
  ε.symm.permCongrHom.toMonoidHom.comp (WreathProduct.toPerm B T (Fin s) (Fin r))

namespace IsMinimalBlock

variable {w : ℕ} {U : Subgroup (Perm (Fin w))} [IsPretransitive U (Fin w)] {x : Fin w}
variable {B : Set (Fin w)} (hB : IsMinimalBlock U x B)

/-- The group induced on the block of `x`, with the block points numbered. -/
abbrev finBaseGroup (_ : IsMinimalBlock U x B) : Subgroup (Perm (Fin (Nat.card B))) :=
  numberedGroup (inducedGroup (stabilizer U B) B) (Finite.equivFin B)

/-- The group induced on the blocks, with the blocks numbered. -/
abbrev finTopGroup (_ : IsMinimalBlock U x B) :
    Subgroup (Perm (Fin (Nat.card (blockSystem U B)))) :=
  numberedGroup (inducedGroup U (blockSystem U B)) (Finite.equivFin (blockSystem U B))

omit [IsPretransitive U (Fin w)] in
theorem card_finBaseGroup :
    Nat.card hB.finBaseGroup = Nat.card (inducedGroup (stabilizer U B) B) :=
  card_numberedGroup

omit [IsPretransitive U (Fin w)] in
theorem finTopGroup_pretransitive :
    IsPretransitive hB.finTopGroup (Fin (Nat.card (blockSystem U B))) :=
  inferInstance

theorem exists_locallyFull_fin_wreath_chart :
    ∃ L : Subgroup (WreathProduct hB.finBaseGroup hB.finTopGroup
        (Fin (Nat.card (blockSystem U B)))),
      L.map WreathProduct.rightHom = ⊤ ∧
        WreathProduct.SurjectiveOnBlockStabilizers L.subtype ∧
        ∃ e : Fin w ≃ Fin (Nat.card B) × Fin (Nat.card (blockSystem U B)),
          L.map (numberedWreathPermHom _ _ e) = U ∧ Group.rank L = Group.rank U := by
  let S := hB.canonicalLabelling
  obtain ⟨g⟩ : Nonempty (Transversal U S.baseLabel) := inferInstance
  let eF := Finite.equivFin B
  let eB := Finite.equivFin (blockSystem U B)
  let eD := numberedGroupEquiv (inducedGroup (stabilizer U B) B) eF
  let eQ := numberedGroupEquiv (inducedGroup U (blockSystem U B)) eB
  have hQ : ∀ (q : inducedGroup U (blockSystem U B)) (b : blockSystem U B),
      eB (q • b) = eQ q • eB b := fun q b ↦ (toNumberedGroup_smul q b).symm
  have hD : ∀ (d : inducedGroup (stabilizer U B) B) (y : B), eF (d • y) = eD d • eF y :=
    fun d y ↦ (toNumberedGroup_smul d y).symm
  let ρ := S.imprimitiveEmbedding g
  let ψ := (WreathProduct.relabelEquiv eD eQ eB hQ).toMonoidHom.comp ρ
  let E := S.pointEquiv g
  let e : Fin w ≃ Fin (Nat.card B) × Fin (Nat.card (blockSystem U B)) :=
    E.symm.trans (eF.prodCongr eB)
  have hdecode : (numberedWreathPermHom _ _ e).comp ψ = U.subtype := by
    refine MonoidHom.ext fun u ↦ Equiv.ext fun ω ↦ ?_
    have hmove : ψ u • e ω = (eF.prodCongr eB) (ρ u • E.symm ω) :=
      (WreathProduct.prodCongr_smul_relabelEquiv eD eQ eB hQ eF hD (ρ u) (E.symm ω)).symm
    show e.symm (ψ u • e ω) = u • ω
    rw [hmove]
    calc E ((eF.prodCongr eB).symm ((eF.prodCongr eB) (ρ u • E.symm ω)))
        = E (ρ u • E.symm ω) := congrArg E ((eF.prodCongr eB).symm_apply_apply _)
      _ = u • E (E.symm ω) := S.pointEquiv_imprimitiveEmbedding_smul g u (E.symm ω)
      _ = u • ω := by rw [Equiv.apply_symm_apply]
  have hinj : Function.Injective ψ :=
    (WreathProduct.relabelEquiv eD eQ eB hQ).injective.comp (S.imprimitiveEmbedding_injective g)
  refine ⟨ψ.range, ?_, ?_, e, ?_, (Group.rank_congr (MonoidHom.ofInjective hinj)).symm⟩
  · refine eq_top_iff.mpr fun q _ ↦ ?_
    obtain ⟨q₀, rfl⟩ := eQ.surjective q
    obtain ⟨u, rfl⟩ := toInducedGroup_surjective q₀
    exact ⟨ψ u, ⟨u, rfl⟩, rfl⟩
  · intro i d
    obtain ⟨⟨u, hu⟩, hud⟩ := S.surjectiveOnBlockStabilizers_imprimitiveEmbedding g
      (eB.symm i) (eD.symm d)
    have hu' : (ρ u).right • eB.symm i = eB.symm i := hu
    have hud' : (ρ u).left (eB.symm i) = eD.symm d := hud
    refine ⟨⟨⟨ψ u, u, rfl⟩, ?_⟩, ?_⟩
    · show eQ (ρ u).right • i = i
      calc eQ (ρ u).right • i = eQ (ρ u).right • eB (eB.symm i) := by rw [eB.apply_symm_apply]
        _ = eB ((ρ u).right • eB.symm i) := (hQ _ _).symm
        _ = i := by rw [hu', eB.apply_symm_apply]
    · show eD ((ρ u).left (eB.symm i)) = d
      rw [hud', MulEquiv.apply_symm_apply]
  · rw [MonoidHom.map_range, hdecode, Subgroup.range_subtype]

theorem exists_fin_wreath_chart :
    ∃ L : Subgroup (WreathProduct hB.finBaseGroup hB.finTopGroup
        (Fin (Nat.card (blockSystem U B)))),
      L.map WreathProduct.rightHom = ⊤ ∧
        ∃ e : Fin w ≃ Fin (Nat.card B) × Fin (Nat.card (blockSystem U B)),
          L.map (numberedWreathPermHom _ _ e) = U ∧ Group.rank L = Group.rank U := by
  obtain ⟨L, htop, -, hrest⟩ := hB.exists_locallyFull_fin_wreath_chart
  exact ⟨L, htop, hrest⟩

end IsMinimalBlock

end Erdos1162
