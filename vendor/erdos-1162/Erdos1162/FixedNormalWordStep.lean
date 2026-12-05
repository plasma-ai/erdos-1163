module

public import Erdos1162.OrbitFibreMoment
import Mathlib.Logic.Equiv.Basic

/-!
# Fixed-normal steps of subgroup words

Over a suffix subgroup `J` and a fixed normal subgroup `N` of `L`, the orbit fibres of `J` over `L`
with second Goursat kernel `N` correspond to the epimorphisms `J → L ⧸ N`
(`fixedNormalOrbitFibreEquiv`). Defines the step type `FixedNormalWordStep` over a set of suffixes
and shows that its cardinality is the sum over suffixes of these epimorphism counts
(`fixedNormalWordStepEquiv`, `card_fixedNormalWordStep`).
-/

@[expose] public section

open scoped BigOperators

namespace Erdos1162

variable {G L : Type*} [Group G] [Group L]

/-- Over one literal suffix subgroup and fixed head denominator, the possible
extensions correspond to the surjections onto that particular head quotient. -/
noncomputable def fixedNormalOrbitFibreEquiv (J : Subgroup G) (N : Subgroup L) [N.Normal] :
    {S : OrbitFibre J L // S.val.goursatSnd = N} ≃
      {f : J →* L ⧸ N // Function.Surjective f} := by
  let e := orbitQuotientMapEquivFibre J (L := L)
  let f (q : {f : J →* L ⧸ N // Function.Surjective f}) :
      {S : OrbitFibre J L // S.val.goursatSnd = N} :=
    ⟨e ⟨⟨N,inferInstance⟩,q⟩,orbitQuotientMapEquivFibre_goursatSnd ⟨⟨N,inferInstance⟩,q⟩⟩
  refine (Equiv.ofBijective f ⟨?_,?_⟩).symm
  · intro q q' h
    have he := e.injective (congrArg Subtype.val h)
    exact eq_of_heq (Sigma.mk.inj he).2
  · intro S
    rcases hq : e.symm S.val with ⟨⟨M,hM⟩,q⟩
    have he : e ⟨⟨M,hM⟩,q⟩ = S.val := by
      rw [← hq]
      exact e.apply_symm_apply _
    have hS := S.property
    rw [← he,orbitQuotientMapEquivFibre_goursatSnd] at hS
    change M = N at hS
    subst M
    exact ⟨q,Subtype.ext he⟩

/-- Extensions at one step of a word with fixed normal data at its head.
The suffix set can specify any fixed earlier normal-subgroup data. -/
abbrev FixedNormalWordStep (suffixes : Set (Subgroup G)) (N : Subgroup L) :=
  {S : Subgroup (G × L) // S.map (MonoidHom.fst G L) ∈ suffixes ∧
    S.map (MonoidHom.snd G L) = ⊤ ∧ S.goursatSnd = N}

/-- The head step preserves the actual suffix and counts epimorphisms onto the
fixed literal quotient over each suffix. -/
noncomputable def fixedNormalWordStepEquiv (suffixes : Set (Subgroup G)) (N : Subgroup L) [N.Normal] :
    FixedNormalWordStep suffixes N ≃
      Σ J : suffixes, {f : J.val →* L ⧸ N // Function.Surjective f} := by
  let exterior (S : FixedNormalWordStep suffixes N) : Subgroup G := S.val.map (MonoidHom.fst G L)
  let localEquiv (J : suffixes) : {S : FixedNormalWordStep suffixes N // exterior S = J.val} ≃
      {S : OrbitFibre J.val L // S.val.goursatSnd = N} :=
    { toFun := fun S => ⟨⟨S.val.val,S.property,S.val.property.2.1⟩,S.val.property.2.2⟩
      invFun := fun S => ⟨⟨S.val.val,S.val.property.1.symm ▸ J.property,S.val.property.2,S.property⟩,
        S.val.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Equiv.sigmaSubtypeFiberEquiv exterior suffixes (fun S => S.property.1)).symm.trans
    (Equiv.sigmaCongrRight (fun J => (localEquiv J).trans (fixedNormalOrbitFibreEquiv J.val N)))

theorem fixedNormalWordStepEquiv_symm_val (suffixes : Set (Subgroup G))
    (N : Subgroup L) [N.Normal]
    (q : Σ J : suffixes, {f : J.val →* L ⧸ N // Function.Surjective f}) :
    ((fixedNormalWordStepEquiv suffixes N).symm q).val =
      (quotientFibre N q.2.val q.2.property).val := rfl

/-- Each fixed-normal history step is the sum of the literal epimorphism counts. -/
theorem card_fixedNormalWordStep [Finite G] [Finite L]
    (suffixes : Set (Subgroup G)) [Fintype suffixes] (N : Subgroup L) [N.Normal] :
    Nat.card (FixedNormalWordStep suffixes N) =
      ∑ J : suffixes, Nat.card {f : J.val →* L ⧸ N // Function.Surjective f} := by
  let : ∀ J : suffixes, Finite (J.val →* L ⧸ N) := fun J =>
    Finite.of_injective (fun f : J.val →* L ⧸ N => (f : J.val → L ⧸ N)) DFunLike.coe_injective
  let : ∀ J : suffixes, Finite {f : J.val →* L ⧸ N // Function.Surjective f} := fun _ =>
    Finite.of_injective Subtype.val Subtype.val_injective
  rw [Nat.card_congr (fixedNormalWordStepEquiv suffixes N),Nat.card_sigma]

/-- info: 'Erdos1162.card_fixedNormalWordStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_fixedNormalWordStep

end Erdos1162
