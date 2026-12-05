module

public import Erdos1162.PointStabilizerJordan
public import Erdos1162.ConfigurationJointProjection
public import Erdos1162.CanonicalConfiguration

/-!
# Jointly full configurations exclude point-stabilizer comparators

For a jointly full labelled configuration, any choice of local group elements on at most `w` profile
blocks lifts to a single element of the realized subgroup (`jointFull_realization_lifts`). In even
degree, if the realization of a full configuration induces the point-stabilizer comparator of a
primitive group of width `w ≥ 13`, then the configuration is not jointly full at `w`
(`even_marked_pointStabilizer_not_jointFull`), since full joint projection would isolate a
nontrivial critical orbit inside the comparator.
-/

@[expose] public section

open Equiv MulAction

namespace Erdos1162

variable (M : (i : Fin 6) → BinaryOrbitBlock (profileOrbitDegree i) (profileOrbitRank i)
  (profileOrbitKernelCard i) (profileOrbitNormalizer i)) {R : ℕ} {ε : Bool}

theorem jointFull_realization_lifts {w : ℕ} (c : LabelledConfiguration R ε)
    (hc : ConfigurationJointFull w c) (t : Finset (ProfileBlock ε c.1.val)) (ht : t.card ≤ w)
    (a : ∀ i : ProfileBlock ε c.1.val, (M i.1).group) :
    ∃ g ∈ realizeProfileConfiguration M c, ∀ i ∈ t, ∀ y : Fin (profileOrbitDegree i.1),
      g (profilePointLabel c.1 c.2.1 ⟨i,y⟩) = profilePointLabel c.1 c.2.1 ⟨i,(a i).val y⟩ := by
  classical
  let q (i : ProfileBlock ε c.1.val) := (M i.1).quotient
  have h := Submodule.eq_top_iff'.mp (hc t ht) (fun i : ↥t => (q i.val (a i.val)).toAdd)
  obtain ⟨z,hz,he⟩ := h
  let v := configurationQuotientEquiv c.1 (Multiplicative.ofAdd z)
  have hv : v ∈ configurationQuotientSubgroup c.1 c.2.2 := ⟨_,hz,rfl⟩
  choose lifts hlifts using fun i : ProfileBlock ε c.1.val => (M i.1).quotient_surjective (v i)
  let f (i : ProfileBlock ε c.1.val) := if i ∈ t then a i else lifts i
  have hf : blockMap q f = v := by
    funext i
    change q i (if i ∈ t then a i else lifts i) = v i
    split_ifs with hi
    · exact (congrFun he ⟨i,hi⟩).symm
    · exact hlifts i
  refine ⟨_,⟨f,show blockMap q f ∈ configurationQuotientSubgroup c.1 c.2.2 from hf ▸ hv,rfl⟩,?_⟩
  intro i hi y
  change labelledPermHom _ _ _ = _
  rw [labelledPermHom_apply_block]
  simp [blockMap,f,hi]

/-- A literal marked comparator meets a nontrivial critical orbit in even degree.
Full joint projection isolates that orbit inside the comparator. -/
theorem even_marked_pointStabilizer_not_jointFull {w : ℕ} (hw : 13 ≤ w)
    (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w)) (x : Fin w)
    (c : LabelledConfiguration R false) (hc : ConfigurationFull c)
    (u : Fin (w-1) ↪ Fin (2*R+false.toNat))
    (hmark : InducesLocalAction (realizeProfileConfiguration M c) u (pointStabilizerComparator U x)) :
    ¬ ConfigurationJointFull w c := by
  classical
  intro hjoint
  let label := profilePointLabel c.1 c.2.1
  let idx (k : Fin (w-1)) := (label.symm (u k)).1
  let t := Finset.univ.image idx
  have ht : t.card ≤ w := (Finset.card_image_le.trans (by simp))
  let k₀ : Fin (w-1) := ⟨0,by omega⟩
  let i := idx k₀
  let d := profileOrbitDegree i.1
  have hi : 2 ≤ d ∧ d ≤ 8 := by
    have hd (j : Fin 6) (hj : 0 < profileMultiplicity false c.1.val j) :
        2 ≤ profileOrbitDegree j ∧ profileOrbitDegree j ≤ 8 := by
      fin_cases j <;> simp_all [profileMultiplicity,profileOrbitDegree]
    exact hd i.1 (Nat.zero_lt_of_lt i.2.isLt)
  have hinside (y : Fin d) : ∃ k, u k = label ⟨i,y⟩ := by
    have hy : label ⟨i,y⟩ ∈ orbit (realizeProfileConfiguration M c) (u k₀) := by
      apply (mem_orbit_realizeProfileConfiguration_iff M c hc _ _).mpr
      change (label.symm _).1 = (label.symm (label ⟨i,y⟩)).1
      rw [label.symm_apply_apply]
    obtain ⟨g,hg⟩ := hy
    obtain ⟨l,hl⟩ := hmark.1 g.val g.property
    exact ⟨l.val k₀,(hl k₀).symm.trans hg⟩
  choose s hs using hinside
  let e : Fin d ↪ Fin (w-1) := ⟨s,fun a b h => by
    have he := label.injective ((hs a).symm.trans ((congrArg u h).trans (hs b)))
    simpa using he⟩
  have he (y : Fin d) : u (e y) = label ⟨i,y⟩ := hs y
  let V := (M i.1).group
  have hisolate (a : V) : Perm.viaEmbeddingHom e a.val ∈ pointStabilizerComparator U x := by
    let z (j : ProfileBlock false c.1.val) : (M j.1).group :=
      if h : j=i then h.symm ▸ a else 1
    obtain ⟨g,hg,ha⟩ := jointFull_realization_lifts M c hjoint t ht z
    obtain ⟨l,hl⟩ := hmark.1 g hg
    suffices h : l.val = Perm.viaEmbeddingHom e a.val by exact h ▸ l.property
    apply Equiv.ext
    intro k
    apply u.injective
    rw [← hl k]
    by_cases hk : k ∈ Set.range e
    · obtain ⟨y,rfl⟩ := hk
      rw [Perm.viaEmbeddingHom_apply,Perm.viaEmbedding_apply,he,he]
      have hit : i ∈ t := Finset.mem_image.mpr ⟨k₀,Finset.mem_univ _,rfl⟩
      simpa [z] using ha i hit y
    · rw [Perm.viaEmbeddingHom_apply,Perm.viaEmbedding_apply_of_notMem _ _ _ hk]
      let z₀ := label.symm (u k)
      have hz : label ⟨idx k,z₀.2⟩ = u k := label.apply_symm_apply _
      have hne : idx k ≠ i := by
        intro h
        obtain ⟨y,hy⟩ : ∃ y : Fin d, label ⟨i,y⟩ = u k := by
          have changeBlock {j j' : ProfileBlock false c.1.val} (hjj : j = j')
              (z : Fin (profileOrbitDegree j.1)) :
              ∃ y : Fin (profileOrbitDegree j'.1), label ⟨j',y⟩ = label ⟨j,z⟩ := by
            subst j'
            exact ⟨z,rfl⟩
          obtain ⟨y,hy⟩ := changeBlock h z₀.2
          exact ⟨y,hy.trans hz⟩
        exact hk ⟨y,u.injective ((he y).trans hy)⟩
      have ht' : idx k ∈ t := Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
      have hh := ha (idx k) ht' z₀.2
      rw [← hz]
      simpa [z,hne,label] using hh
  have hlocal : InducesLocalAction (pointStabilizerComparator U x) e V := by
    constructor
    · intro l hl
      obtain ⟨g,⟨f,hf,rfl⟩,hg⟩ := hmark.2 ⟨l,hl⟩
      refine ⟨f i,fun y => u.injective ?_⟩
      rw [← hg (e y),he,he]
      exact labelledPermHom_apply_block _ _ _ _
    · intro a
      exact ⟨_,hisolate a,fun y => by rw [Perm.viaEmbeddingHom_apply,Perm.viaEmbedding_apply]⟩
  apply pointStabilizerComparator_no_transitive_proper_localKernel U hU x e V hlocal hi.1 (by omega)
  constructor
  intro a b
  obtain ⟨g,hg⟩ := (M i.1).transitive a b
  exact ⟨⟨g,hisolate g⟩,hg⟩

/-- info: 'Erdos1162.even_marked_pointStabilizer_not_jointFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms even_marked_pointStabilizer_not_jointFull

end Erdos1162
