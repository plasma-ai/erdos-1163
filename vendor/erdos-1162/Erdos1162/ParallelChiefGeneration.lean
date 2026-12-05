module

public import Erdos1162.ParallelCoreQuotient
public import Erdos1162.ChiefSeries
public import Erdos1162.SolubleCoreTower
public import Erdos1162.OrbitProductCoarseReduction
import Mathlib.Tactic.Positivity

/-!
# Parallel chief towers and soluble generation of subdirect products

Through quotient images by local chief levels, a faithful subdirect product of groups of order at
most `B` descends by surjections with alternately abelian kernels (`abelianTransition_kernel`) and
semisimple kernels of bounded rank (`semisimpleTransition_rank`) to the trivial group within `B`
rounds (`final_subsingleton`). Hence `exists_soluble_core_of_subdirect` generates it over a soluble
subgroup with at most `2B²(log₂(B+1)+2)(log₂(|I|+2)+1)` further elements, giving
`orbit_cutoff_soluble_generation`. Assuming nilpotent generation and a labelled nilpotent count,
`coarse_of_nilpotent_core` shows that for every `δ > 0` the subgroups of `S_b` with orbit cutoff `C`
eventually number at most `2^((1/16+δ)b²)`.
-/

@[expose] public section

noncomputable section

namespace Erdos1162.ParallelChiefTower
open ParallelCoreQuotient ChiefSeries
open scoped BigOperators

section Transition

variable {A I : Type} [Group A] {F : I → Type} [∀ i, Group (F i)]
  (f : ∀ i, A →* F i) (L U : ∀ i, Subgroup (F i))
  [∀ i, (L i).Normal] [∀ i, (U i).Normal] (hLU : ∀ i, L i ≤ U i)

/-- A later local quotient receives the canonical map from the earlier one. -/
def localTransition (i : I) : (F i ⧸ L i) →* (F i ⧸ U i) :=
  QuotientGroup.map (L i) (U i) (MonoidHom.id _) (by simpa only [Subgroup.comap_id] using hLU i)

theorem localTransition_ker (i : I) :
    (localTransition L U hLU i).ker = (U i).map (QuotientGroup.mk' (L i)) := by
  unfold localTransition
  rw [QuotientGroup.ker_map,Subgroup.comap_id]

/-- Move between the two actual images of the same original group. -/
def transition : QuotientImage f L →* QuotientImage f U :=
  (MonoidHom.pi fun i => (localTransition L U hLU i).comp (quotientCoordinate f L i)).codRestrict
    (QuotientImage f U) (fun x => by
      obtain ⟨a,ha⟩ := x.property
      refine ⟨a,?_⟩
      funext i
      change QuotientGroup.mk' (U i) (f i a) = localTransition L U hLU i (x.val i)
      rw [← congrFun ha i]
      rfl)

theorem transition_surjective : Function.Surjective (transition f L U hLU) := by
  intro y
  obtain ⟨a,ha⟩ := y.property
  exact ⟨quotientProjection f L a,Subtype.ext ha⟩

theorem mem_transition_ker (x : QuotientImage f L) :
    x ∈ (transition f L U hLU).ker ↔
      ∀ i, quotientCoordinate f L i x ∈ (U i).map (QuotientGroup.mk' (L i)) := by
  constructor
  · intro hx i
    rw [← localTransition_ker L U hLU i]
    apply MonoidHom.mem_ker.mpr
    exact congrFun (congrArg Subtype.val (MonoidHom.mem_ker.mp hx)) i
  · intro hx
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    funext i
    have hi := hx i
    rw [← localTransition_ker L U hLU i] at hi
    exact MonoidHom.mem_ker.mp hi

/-- The step between original images has exactly the kernel of the
parallel quotient by the local sections. -/
theorem transition_ker_eq :
    (transition f L U hLU).ker =
      (quotientProjection (quotientCoordinate f L) (fun i => (U i).map (QuotientGroup.mk' (L i)))).ker := by
  ext x
  rw [mem_transition_ker,mem_quotientProjection_ker]

end Transition

section Tower

variable {A I : Type} [Group A] {F : I → Type} [∀ i, Group (F i)]
  (f : ∀ i, A →* F i) (D : ∀ i, ChiefSeries (F i))

/-- The actual image at the beginning of a parallel round. -/
abbrev FullImage (d : ℕ) := QuotientImage f (fun i => level (D i) d)

/-- The actual image between the abelian and semisimple slots. -/
abbrev MiddleImage (d : ℕ) := QuotientImage f (fun i => splitLevel (D i) d)

def abelianTransition (d : ℕ) : FullImage f D d →* MiddleImage f D d :=
  transition f _ _ (fun i => level_le_splitLevel (D i) d)

def semisimpleTransition (d : ℕ) : MiddleImage f D d →* FullImage f D (d+1) :=
  transition f _ _ (fun i => splitLevel_le_level_succ (D i) d)

theorem abelianTransition_surjective (d : ℕ) : Function.Surjective (abelianTransition f D d) :=
  transition_surjective f _ _ _

theorem semisimpleTransition_surjective (d : ℕ) :
    Function.Surjective (semisimpleTransition f D d) :=
  transition_surjective f _ _ _

/-- The first image is isomorphic to the original group when its
coordinate maps are jointly faithful. -/
noncomputable def initialEquiv (hf : Function.Injective (fun a i => f i a)) :
    A ≃* FullImage f D 0 := by
  let N (i : I) := level (D i) 0
  let q := quotientProjection f N
  refine MulEquiv.ofBijective q ⟨?_,quotientProjection_surjective f N⟩
  apply (MonoidHom.ker_eq_bot_iff q).mp
  apply bot_unique
  intro a ha
  apply Subgroup.mem_bot.mpr
  apply hf
  funext i
  have hi := (mem_quotientProjection_ker f N a).mp ha i
  change f i a ∈ level (D i) 0 at hi
  rw [level_zero,Subgroup.mem_bot] at hi
  simpa only [map_one] using hi

/-- The first epimorphism in each round has abelian kernel. -/
theorem abelianTransition_kernel (d : ℕ) : IsMulCommutative (abelianTransition f D d).ker := by
  unfold abelianTransition
  rw [transition_ker_eq]
  exact kernel_commutative _ _ (quotientCoordinate_joint_injective f _) (fun i => isMulCommutative_map_splitLevel (D i) d)


private structure LocalCoordinates (G : Type) [Group G] where
  count : ℕ
  count_le : count ≤ Nat.card G
  factor : Fin count → Type
  [groupFactor : ∀ i, Group (factor i)]
  [finiteFactor : ∀ i, Finite (factor i)]
  [simpleFactor : ∀ i, IsSimpleGroup (factor i)]
  centerless : ∀ i, IsCenterless (factor i)
  proj : ∀ i, G →* factor i
  onto : ∀ i, Function.Surjective (proj i)
  separate : Function.Injective (fun g i => proj i g)

attribute [local instance] LocalCoordinates.groupFactor LocalCoordinates.finiteFactor
  LocalCoordinates.simpleFactor

private theorem coordinates_of_slot {Q : Type} [Group Q] [Finite Q] (N : Subgroup Q)
    (h : IsTrivialOrPowerOfSimple N) : Nonempty (LocalCoordinates N) := by
  classical
  rcases h with h | ⟨D⟩
  · subst N
    exact ⟨{
      count := 0, count_le := Nat.zero_le _, factor := fun _ => PUnit,
      simpleFactor := fun i => i.elim0, centerless := fun i => i.elim0,
      proj := fun i => i.elim0, onto := fun i => i.elim0,
      separate := fun _ _ _ => Subsingleton.elim _ _ }⟩
  · obtain ⟨D⟩ := D
    have hcount : D.n ≤ Nat.card N := by
      rw [Nat.card_congr D.equiv.toEquiv,Nat.card_fun,Nat.card_fin]
      exact (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left Finite.one_lt_card D.n)
    refine ⟨{
      count := D.n, count_le := hcount, factor := fun _ => D.T,
      centerless := fun _ => D.isCenterless,
      proj := fun i => (Pi.evalMonoidHom _ i).comp D.equiv.toMonoidHom,
      onto := fun i x => ⟨D.equiv.symm (fun _ => x),by simp⟩,
      separate := fun _ _ he => D.equiv.injective he }⟩

theorem semisimpleTransition_rank [Finite A] [Fintype I] [∀ i, Finite (F i)]
    (hf : ∀ i, Function.Surjective (f i)) (B : ℕ) (hB : ∀ i, Nat.card (F i) ≤ B) (d : ℕ) :
    Group.rank (semisimpleTransition f D d).ker ≤
      2*B*(Nat.log 2 (B+1)+2)*(Nat.log 2 (Nat.card I+2)+1) := by
  classical
  let L (i : I) := splitLevel (D i) d
  let U (i : I) := level (D i) (d+1)
  let N (i : I) := (U i).map (QuotientGroup.mk' (L i))
  let C (i : I) := (coordinates_of_slot (N i) (isTrivialOrPowerOfSimple_map_splitLevel (D i) d)).some
  have hN (i : I) : Nat.card (N i) ≤ B := (N i).card_le_card_group.trans
    ((Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective (L i))).trans (hB i))
  unfold semisimpleTransition
  rw [transition_ker_eq]
  apply kernel_rank_of_simple_coordinates (quotientCoordinate f L) N
    (quotientCoordinate_surjective f L hf) (quotientCoordinate_joint_injective f L)
    (fun i => Fin (C i).count) (fun i => (C i).factor) (fun i => (C i).centerless)
    (fun i => (C i).proj) (fun i => (C i).onto) (fun i => (C i).separate)
  · intro i
    rw [Nat.card_fin]
    exact (C i).count_le.trans (hN i)
  · intro i j
    exact (Nat.card_le_card_of_surjective _ ((C i).onto j)).trans (hN i)

/-- The tower reaches the trivial group within two slots per unit of the
common local order bound. -/
theorem final_subsingleton [∀ i, Finite (F i)] (B : ℕ) (hB : ∀ i, Nat.card (F i) ≤ B) :
    Subsingleton (FullImage f D B) := by
  constructor
  intro a b
  apply Subtype.ext
  funext i
  have hi (y : F i ⧸ level (D i) B) : y = 1 := by
    obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective _ y
    apply (QuotientGroup.eq_one_iff z).mpr
    rw [level_eq_top_of_card_le (D i) (hB i)]
    exact Subgroup.mem_top _
  exact (hi (a.val i)).trans (hi (b.val i)).symm

end Tower


/-- Every subdirect product of groups of order at most B is generated over
a soluble subgroup at logarithmic cost in its number of coordinates. -/
theorem exists_soluble_core_of_subdirect {A I : Type} [Group A] [Finite A] [Fintype I]
    {F : I → Type} [∀ i, Group (F i)] [∀ i, Finite (F i)]
    (f : ∀ i, A →* F i) (hfull : ∀ i, Function.Surjective (f i))
    (hfaithful : Function.Injective (fun a i => f i a))
    (B : ℕ) (hB : ∀ i, Nat.card (F i) ≤ B) :
    ∃ (K : Subgroup A) (S : Finset A), Group.IsSolvable K ∧
      S.card ≤ B*(2*B*(Nat.log 2 (B+1)+2))*(Nat.log 2 (Nat.card I+2)+1) ∧
      Subgroup.closure ((S : Set A) ∪ K) = ⊤ := by
  let D (i : I) := chiefSeries (F i)
  rw [Nat.mul_assoc B]
  exact exists_soluble_core_of_bounded_tower (fun d => ↥(FullImage f D d)) (fun d => ↥(MiddleImage f D d))
    (abelianTransition f D) (semisimpleTransition f D) (initialEquiv f D hfaithful) B _
    (final_subsingleton f D B hB) (fun d _ => abelianTransition_surjective f D d)
    (fun d _ => semisimpleTransition_surjective f D d) (fun d _ => abelianTransition_kernel f D d)
    (fun d _ => semisimpleTransition_rank f D hfull B hB d)

end Erdos1162.ParallelChiefTower

namespace Erdos1162.BoundedOrbitCount

theorem orbit_cutoff_soluble_generation (C : ℕ) :
    SolubleGeneration C (C.factorial*(2*C.factorial*(Nat.log 2 (C.factorial+1)+2))) :=
  solubleGeneration_of_subdirect C _ fun f hs hf hB =>
    ParallelChiefTower.exists_soluble_core_of_subdirect f hs hf C.factorial hB

/-- The nonabelian layers now have unconditional generation bounds. Only
the soluble-to-nilpotent supplement and labelled nilpotent count enter here. -/
theorem coarse_of_nilpotent_core (C K : ℕ) (hn : NilpotentGeneration C K) (A : ℝ) (hA : 0 ≤ A)
    (hNil : ∀ b : ℕ, (Nat.card (NilpotentOrbitFamily C b):ℝ) ≤
      (2:ℝ)^((b:ℝ)^2/16 + A*b*Real.logb 2 (b+2))) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ b : ℕ in Filter.atTop, (Nat.card (Family C b):ℝ) ≤ (2:ℝ)^((1/16+δ)*(b:ℝ)^2) :=
  coarse_of_nilpotent C _ K (orbit_cutoff_soluble_generation C) hn A hA hNil δ hδ

end Erdos1162.BoundedOrbitCount

/-- info: 'Erdos1162.BoundedOrbitCount.orbit_cutoff_soluble_generation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.BoundedOrbitCount.orbit_cutoff_soluble_generation

/-- info: 'Erdos1162.ParallelChiefTower.exists_soluble_core_of_subdirect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.ParallelChiefTower.exists_soluble_core_of_subdirect

/-- info: 'Erdos1162.BoundedOrbitCount.coarse_of_nilpotent_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.BoundedOrbitCount.coarse_of_nilpotent_core
