module

public import Erdos1162.BlockModel
public import Erdos1162.LabelledProfiles
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.EquivFin

/-!
# Coordinates of labelled configurations

`ProfileBlock ε p` indexes blocks by orbit type and occurrence. For a profile `p` in the rank-`R`
fibre, `card_profileCoordinate` counts exactly `R` binary quotient coordinates,
`configurationCoordinates` reindexes `𝔽₂^R` by block and `configurationProjection` projects onto a
single block's quotient space. `configurationQuotientEquiv` gives the corresponding group
isomorphism, and `ConfigurationFull x` requires the subspace of a labelled configuration to project
onto every block's quotient space.
-/

@[expose] public section

namespace Erdos1162

/-- A block is identified by its orbit type and its occurrence within that type. -/
abbrev ProfileBlock (ε : Bool) (p : OrbitProfile) := Σ i : Fin 6, Fin (profileMultiplicity ε p i)

theorem profileOrbitRank_le_four (i : Fin 6) : profileOrbitRank i ≤ 4 := by
  fin_cases i <;> decide

variable {R : ℕ} {ε : Bool}

theorem card_profileBlock_le (p : ↥(profileFiber R ε)) :
    Nat.card (ProfileBlock ε p.val) ≤ R + 1 := by
  obtain ⟨⟨⟨⟨⟨b, v⟩, a⟩, e⟩, s⟩, hp⟩ := p
  obtain ⟨hs, hr⟩ := mem_profileFiber.mp hp
  simp only [ProfileBlock, Nat.card_sigma, Nat.card_fin]
  cases ε <;> cases s <;> simp_all [Fin.sum_univ_succ, profileMultiplicity, profileRank,
    lightDegree] <;> omega

abbrev ProfileCoordinate (ε : Bool) (p : OrbitProfile) :=
  Σ i : ProfileBlock ε p, Fin (profileOrbitRank i.1)

/-- The coordinates in all binary orbit quotients have total dimension equal to the profile rank. -/
theorem card_profileCoordinate (p : ↥(profileFiber R ε)) :
    Fintype.card (ProfileCoordinate ε p.val) = R := by
  obtain ⟨⟨⟨⟨⟨b, v⟩, a⟩, e⟩, s⟩, hp⟩ := p
  obtain ⟨hs, hr⟩ := mem_profileFiber.mp hp
  simp only [ProfileCoordinate, ProfileBlock, Fintype.card_sigma, Fintype.card_fin, Fintype.sum_sigma,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  cases ε <;> cases s <;> simp_all [Fin.sum_univ_succ, profileMultiplicity, profileOrbitRank,
    profileRank, lightDegree] <;> omega

/-- Reindex the binary space of dimension R by the separate coordinates of all orbit blocks. -/
noncomputable def configurationCoordinates (p : ↥(profileFiber R ε)) :
    (Fin R → ZMod 2) ≃ₗ[ZMod 2] ((i : ProfileBlock ε p.val) → Fin (profileOrbitRank i.1) → ZMod 2) :=
  let e := Fintype.equivFinOfCardEq (card_profileCoordinate p)
  { toFun := fun f i j => f (e ⟨i, j⟩)
    invFun := fun g k => g (e.symm k).1 (e.symm k).2
    left_inv := fun f => funext fun k => congrArg f (e.apply_symm_apply k)
    right_inv := fun g => by
      funext i j
      exact congrArg (fun x : ProfileCoordinate ε p.val => g x.1 x.2) (e.symm_apply_apply ⟨i, j⟩)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- Read the binary quotient vector of a single block. -/
noncomputable def configurationProjection (p : ↥(profileFiber R ε)) (i : ProfileBlock ε p.val) :
    (Fin R → ZMod 2) →ₗ[ZMod 2] (Fin (profileOrbitRank i.1) → ZMod 2) :=
  (LinearMap.proj i).comp (configurationCoordinates p).toLinearMap

theorem configurationProjection_surjective (p : ↥(profileFiber R ε)) (i : ProfileBlock ε p.val) :
    Function.Surjective (configurationProjection p i) := by
  classical
  intro v
  exact ⟨(configurationCoordinates p).symm (Function.update 0 i v),
    by simp [configurationProjection]⟩

/-- The same coordinate decomposition regarded as an isomorphism of binary groups. -/
noncomputable def configurationQuotientEquiv (p : ↥(profileFiber R ε)) :
    Multiplicative (Fin R → ZMod 2) ≃*
      ((i : ProfileBlock ε p.val) → Multiplicative (Fin (profileOrbitRank i.1) → ZMod 2)) where
  toFun := fun v i => Multiplicative.ofAdd (configurationProjection p i v.toAdd)
  invFun := fun w => Multiplicative.ofAdd ((configurationCoordinates p).symm (fun i => (w i).toAdd))
  left_inv := (configurationCoordinates p).left_inv
  right_inv := (configurationCoordinates p).right_inv
  map_mul' := fun v w => funext fun i => (configurationProjection p i).map_add v.toAdd w.toAdd

/-- Full projection to every block is the validity condition for an ideal configuration. -/
def ConfigurationFull (x : LabelledConfiguration R ε) : Prop :=
  ∀ i, x.2.2.map (configurationProjection x.1 i) = ⊤

end Erdos1162
