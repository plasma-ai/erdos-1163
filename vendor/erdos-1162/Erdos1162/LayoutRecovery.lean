module

public import Erdos1162.CanonicalSubgroups
public import Erdos1162.ChartConjugacy

/-!
# Recovery of orbit layouts from orbit actions

With surjective local quotient maps, `isOrbitChart_realizeBlockLift` recovers the prescribed local
permutation group on any block where the quotient subgroup projects surjectively. If two labelled
decompositions into nonempty blocks both give orbit charts for `H` and each local group acts
transitively on its block, `orbit_layout_recovery` gives a bijection between their block index sets
and bijections between corresponding blocks that respect the labels and conjugate the local groups.
-/

public section

namespace Erdos1162

variable {ι κ Ω : Type*} {τ : ι → Type*} {τ' : κ → Type*}

/-- On every fully projected block the permutations induced by the lift
are exactly the prescribed local permutation group. -/
theorem isOrbitChart_realizeBlockLift {B : ι → Type*} [∀ i, Group (B i)]
    (P : ∀ i, Subgroup (Equiv.Perm (τ i))) (e : Sigma τ ≃ Ω)
    (q : ∀ i, P i →* B i) (hq : ∀ i, Function.Surjective (q i))
    (U : Subgroup (∀ i, B i)) (i : ι)
    (hfull : Function.Surjective (fun u : U => u.1 i)) :
    IsOrbitChart (realizeBlockLift P e q U) (P i) (fun x => e ⟨i, x⟩) where
  injective := fun _ _ he => eq_of_heq (Sigma.mk.inj_iff.mp (e.injective he)).2
  restrict := by
    rintro ⟨_, g, _, rfl⟩
    exact ⟨g i, fun x => labelledPermHom_apply_block e _ i x⟩
  lift := by
    intro h
    obtain ⟨g, hg⟩ := full_projection_comap_piMap q hq U i hfull h
    change g.1 i = h at hg
    refine ⟨⟨_, g.1, g.2, rfl⟩, fun x => ?_⟩
    change labelledPermHom e (blockMap (fun i => (P i).subtype) g.1) (e ⟨i, x⟩) = _
    rw [labelledPermHom_apply_block]
    change e ⟨i, (g.1 i).1 x⟩ = e ⟨i, h.1 x⟩
    rw [hg]

variable [∀ i, Nonempty (τ i)]

/-- Choose the target block containing one point of a given source block. -/
private noncomputable def matchingBlock (e : Sigma τ ≃ Ω) (e' : Sigma τ' ≃ Ω) (i : ι) : κ :=
  (e'.symm (e ⟨i, Classical.choice (inferInstance : Nonempty (τ i))⟩)).1

private theorem exists_matchingBlock_equiv (e : Sigma τ ≃ Ω) (e' : Sigma τ' ≃ Ω)
    (H : Subgroup (Equiv.Perm Ω)) (P : ∀ i, Subgroup (Equiv.Perm (τ i)))
    (P' : ∀ j, Subgroup (Equiv.Perm (τ' j)))
    (he : ∀ i, IsOrbitChart H (P i) (fun x => e ⟨i, x⟩))
    (he' : ∀ j, IsOrbitChart H (P' j) (fun y => e' ⟨j, y⟩))
    (ht : ∀ i (x y : τ i), ∃ g : P i, g.1 x = y)
    (ht' : ∀ j (x y : τ' j), ∃ g : P' j, g.1 x = y) (i : ι) :
    ∃ c : τ i ≃ τ' (matchingBlock e e' i),
      (∀ x, e ⟨i, x⟩ = e' ⟨matchingBlock e e' i, c x⟩) ∧
      (P i).map c.permCongrHom.toMonoidHom = P' (matchingBlock e e' i) := by
  apply (he i).exists_equiv (he' _) (ht i) (ht' _)
  let x := Classical.choice (inferInstance : Nonempty (τ i))
  exact ⟨x, (e'.symm (e ⟨i, x⟩)).2, (e'.apply_symm_apply _).symm⟩

variable [∀ j, Nonempty (τ' j)]

/-- Two labelled decompositions giving the same transitive orbit actions differ
only by a permutation of the blocks and conjugacies of the local actions. -/
theorem orbit_layout_recovery (e : Sigma τ ≃ Ω) (e' : Sigma τ' ≃ Ω)
    (H : Subgroup (Equiv.Perm Ω)) (P : ∀ i, Subgroup (Equiv.Perm (τ i)))
    (P' : ∀ j, Subgroup (Equiv.Perm (τ' j)))
    (he : ∀ i, IsOrbitChart H (P i) (fun x => e ⟨i, x⟩))
    (he' : ∀ j, IsOrbitChart H (P' j) (fun y => e' ⟨j, y⟩))
    (ht : ∀ i (x y : τ i), ∃ g : P i, g.1 x = y)
    (ht' : ∀ j (x y : τ' j), ∃ g : P' j, g.1 x = y) :
    ∃ σ : ι ≃ κ, ∀ i, ∃ c : τ i ≃ τ' (σ i),
      (∀ x, e ⟨i, x⟩ = e' ⟨σ i, c x⟩) ∧ (P i).map c.permCongrHom.toMonoidHom = P' (σ i) := by
  classical
  choose c hc hcgroup using exists_matchingBlock_equiv e e' H P P' he he' ht ht'
  choose d hd _ using exists_matchingBlock_equiv e' e H P' P he' he ht' ht
  let σ : ι ≃ κ :=
    { toFun := matchingBlock e e'
      invFun := matchingBlock e' e
      left_inv := by
        intro i
        let x := Classical.choice (inferInstance : Nonempty (τ i))
        exact (congrArg Sigma.fst (e.injective ((hc i x).trans (hd _ _)))).symm
      right_inv := by
        intro j
        let y := Classical.choice (inferInstance : Nonempty (τ' j))
        exact (congrArg Sigma.fst (e'.injective ((hd j y).trans (hc _ _)))).symm }
  exact ⟨σ, fun i => ⟨c i, hc i, hcgroup i⟩⟩

end Erdos1162
