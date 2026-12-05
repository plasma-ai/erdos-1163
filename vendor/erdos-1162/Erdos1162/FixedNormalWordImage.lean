module

public import Erdos1162.FixedNormalWordStep
import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Fixed-normal word steps counted through tail images

Epimorphisms that kill the kernel of a surjection descend uniquely through it (`epiDescendEquiv`).
For a fixed normal subgroup `N` of the head group `L`, `fixedNormalWordImageEquiv` identifies steps
satisfying `containsSuffixKernel` with pairs of a suffix `J` and an epimorphism `P(J) → L ⧸ N`,
where `P` is the suffix map. For coordinate quotient maps, `containsSuffixKernel_of_coordinate`
requires each coordinate denominator to lie in the step when embedded in that coordinate with
trivial head.
-/

public section

open scoped BigOperators

namespace Erdos1162

variable {G H L : Type*} [Group G] [Group H] [Group L]

/-- Surjections that kill the kernel of a given surjection descend uniquely. -/
noncomputable def epiDescendEquiv (p : G →* H) (hp : Function.Surjective p) :
    {q : G →* L // Function.Surjective q ∧ p.ker ≤ q.ker} ≃
      {q : H →* L // Function.Surjective q} := by
  let precompose (q : {q : H →* L // Function.Surjective q}) :
      {q : G →* L // Function.Surjective q ∧ p.ker ≤ q.ker} :=
    ⟨q.val.comp p,q.property.comp hp,fun g hg => by
      rw [MonoidHom.mem_ker] at hg ⊢
      change q.val (p g) = 1
      simp [hg]⟩
  refine (Equiv.ofBijective precompose ⟨?_,?_⟩).symm
  · intro q q' h
    apply Subtype.ext
    ext y
    obtain ⟨x,rfl⟩ := hp y
    exact DFunLike.congr_fun (congrArg Subtype.val h) x
  · intro q
    let e := QuotientGroup.quotientKerEquivOfSurjective p hp
    let f := (QuotientGroup.lift p.ker q.val q.property.2).comp e.symm.toMonoidHom
    have hf (g : G) : f (p g) = q.val g := by
      have h : e (QuotientGroup.mk' p.ker g) = p g := rfl
      change (QuotientGroup.lift p.ker q.val q.property.2) (e.symm (p g)) = q.val g
      rw [← h,MulEquiv.symm_apply_apply]
      rfl
    have hs : Function.Surjective f := by
      intro y
      obtain ⟨g,rfl⟩ := q.property.1 y
      exact ⟨p g,hf g⟩
    exact ⟨⟨f,hs⟩,Subtype.ext (MonoidHom.ext hf)⟩

/-- The quotient map restricted to the actual suffix subgroup, with its literal image as codomain. -/
def suffixImageHom (P : G →* H) (J : Subgroup G) : J →* J.map P :=
  (P.comp J.subtype).codRestrict (J.map P) fun j => ⟨j.val,j.property,rfl⟩

theorem suffixImageHom_surjective (P : G →* H) (J : Subgroup G) :
    Function.Surjective (suffixImageHom P J) := by
  rintro ⟨_,g,hg,rfl⟩
  exact ⟨⟨g,hg⟩,rfl⟩

/-- At the current stage, every element of the raw suffix killed by its fixed
coordinate quotient map already lifts with trivial head. -/
def containsSuffixKernel (P : G →* H) (S : Subgroup (G × L)) : Prop :=
  ∀ j : S.map (MonoidHom.fst G L), P j.val = 1 → (j.val,1) ∈ S

/-- A normalized fixed-normal history step is counted by the epimorphisms from
its actual tail image, with the original suffix subgroup retained as the index. -/
noncomputable def fixedNormalWordImageEquiv (suffixes : Set (Subgroup G))
    (P : G →* H) (N : Subgroup L) [N.Normal] :
    {S : FixedNormalWordStep suffixes N // containsSuffixKernel P S.val} ≃
      Σ J : suffixes, {f : J.val.map P →* L ⧸ N // Function.Surjective f} := by
  let e := fixedNormalWordStepEquiv suffixes N
  let good (q : Σ J : suffixes, {f : J.val →* L ⧸ N // Function.Surjective f}) : Prop :=
    (suffixImageHom P q.1.val).ker ≤ q.2.val.ker
  have hg (q : Σ J : suffixes, {f : J.val →* L ⧸ N // Function.Surjective f}) :
      good q ↔ containsSuffixKernel P (e.symm q).val := by
    rw [fixedNormalWordStepEquiv_symm_val suffixes N q]
    obtain ⟨J,q⟩ := q
    let S := quotientFibre N q.val q.property
    change (suffixImageHom P J.val).ker ≤ q.val.ker ↔ containsSuffixKernel P S.val
    have hlift (j : J.val) : (j.val,1) ∈ S.val ↔ q.val j = 1 := by
      rw [mem_quotientFibre,map_one]
    have hk (j : J.val) : j ∈ (suffixImageHom P J.val).ker ↔ P j.val = 1 := by
      rw [MonoidHom.mem_ker]
      exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
    constructor
    · intro h j hj
      let x : J.val := ⟨j.val,S.property.1.le j.property⟩
      exact (hlift x).mpr (MonoidHom.mem_ker.mp (h ((hk x).mpr hj)))
    · intro h j hj
      let x : S.val.map (MonoidHom.fst G L) := ⟨j.val,S.property.1.ge j.property⟩
      exact MonoidHom.mem_ker.mpr ((hlift j).mp (h x ((hk j).mp hj)))
  refine (e.symm.subtypeEquiv hg).symm.trans ?_
  let split : {q // good q} ≃ Σ J : suffixes,
      {q : {f : J.val →* L ⧸ N // Function.Surjective f} //
        (suffixImageHom P J.val).ker ≤ q.val.ker} :=
    ⟨fun q => ⟨q.val.1,⟨q.val.2,q.property⟩⟩,
      fun q => ⟨⟨q.1,q.2.val⟩,q.2.property⟩,fun _ => rfl,fun _ => rfl⟩
  refine split.trans (Equiv.sigmaCongrRight fun J => ?_)
  let r := suffixImageHom P J.val
  let transport : {f : {f : J.val →* L ⧸ N // Function.Surjective f} // r.ker ≤ f.val.ker} ≃
      {f : J.val →* L ⧸ N // Function.Surjective f ∧ r.ker ≤ f.ker} :=
    ⟨fun f => ⟨f.val.val,f.val.property,f.property⟩,
      fun f => ⟨⟨f.val,f.property.1⟩,f.property.2⟩,fun _ => rfl,fun _ => rfl⟩
  exact transport.trans (epiDescendEquiv r (suffixImageHom_surjective P J.val))

/-- The product of the current literal coordinate quotient maps. -/
def coordinateQuotientHom {ι : Type*} {A : ι → Type*} [∀ i, Group (A i)]
    (N : ∀ i, {K : Subgroup (A i) // K.Normal}) :
    let : ∀ i, (N i).val.Normal := fun i => (N i).property
    (∀ i, A i) →* (∀ i, A i ⧸ (N i).val) := by
  let : ∀ i, (N i).val.Normal := fun i => (N i).property
  exact
    { toFun := fun x i => QuotientGroup.mk' (N i).val (x i)
      map_one' := funext fun i => map_one (QuotientGroup.mk' (N i).val)
      map_mul' := fun x y => funext fun i => map_mul (QuotientGroup.mk' (N i).val) (x i) (y i) }

@[simp] theorem coordinateQuotientHom_apply {ι : Type*} {A : ι → Type*} [∀ i, Group (A i)]
    (N : ∀ i, {K : Subgroup (A i) // K.Normal}) :
    let : ∀ i, (N i).val.Normal := fun i => (N i).property
    ∀ (x : ∀ i, A i) i, coordinateQuotientHom N x i = QuotientGroup.mk' (N i).val (x i) := by
  let : ∀ i, (N i).val.Normal := fun i => (N i).property
  change ∀ (x : ∀ i, A i) i, coordinateQuotientHom N x i = QuotientGroup.mk' (N i).val (x i)
  intro x i
  unfold coordinateQuotientHom
  rfl

/-- The original coordinate denominators supply the required kernel lifts. -/
theorem containsSuffixKernel_of_coordinate {ι : Type*} [Finite ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Group (A i)] (N : ∀ i, {K : Subgroup (A i) // K.Normal})
    (S : Subgroup ((∀ i, A i) × L))
    (hN : ∀ i (x : A i), x ∈ (N i).val → (Pi.mulSingle i x,1) ∈ S) :
    let : ∀ i, (N i).val.Normal := fun i => (N i).property
    containsSuffixKernel (coordinateQuotientHom N) S := by
  let : ∀ i, (N i).val.Normal := fun i => (N i).property
  change containsSuffixKernel (coordinateQuotientHom N) S
  intro j hj
  let f : (∀ i, A i) →* ((∀ i, A i) × L) := (MonoidHom.id _).prod 1
  change j.val ∈ S.comap f
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro i
  change (Pi.mulSingle i (j.val i),1) ∈ S
  apply hN
  have h := congrFun hj i
  exact (QuotientGroup.eq_one_iff (j.val i)).mp h

/-- info: 'Erdos1162.fixedNormalWordImageEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedNormalWordImageEquiv

end Erdos1162
