module

public import Erdos1162.LargeOrbitFibres
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Counting subgroups by a marked local action

Defines `InducesLocalAction H u L` (the permutations `H` induces on the labelled support `u` are
exactly `L`), the support action `supportAction` and the `localKernel`. `inducedLocalActionEquiv`
identifies such subgroups with an exterior subgroup and a fibre over it, so
`card_inducesLocalAction` counts them as the sum of quotient maps over all exterior groups.
`card_subgroups_with_local_action_le_sum`, its restricted version and
`card_subgroups_with_local_action_le` give upper bounds on the number of subgroups admitting some
such support by summing over ordered supports.
-/

@[expose] public section

open Equiv

namespace Erdos1162

/-- The permutations induced by H on the labelled support u are exactly L. -/
def InducesLocalAction {n v : ℕ} (H : Subgroup (Perm (Fin n)))
    (u : Fin v ↪ Fin n) (L : Subgroup (Perm (Fin v))) : Prop :=
  (∀ g ∈ H, ∃ l : L, ∀ i, g (u i) = u (l.val i)) ∧
  ∀ l : L, ∃ g ∈ H, ∀ i, g (u i) = u (l.val i)

/-- Identify a specified support and its complement with the full label set. -/
noncomputable def supportChart {b v : ℕ} (u : Fin v ↪ Fin (b + v)) :
    Fin v ⊕ Fin b ≃ Fin (b + v) := by
  classical
  let inside := Equiv.ofInjective u u.injective
  let outside : ↥((Set.range u)ᶜ : Set (Fin (b + v))) ≃ Fin b := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_compl_set, Fintype.card_congr inside.symm]
    simp)
  exact (Equiv.sumCongr inside outside.symm).trans (Equiv.Set.sumCompl (Set.range u))

theorem supportChart_inl {b v : ℕ} (u : Fin v ↪ Fin (b + v)) (i : Fin v) :
    supportChart u (.inl i) = u i := rfl

noncomputable def supportAction {b v : ℕ} (u : Fin v ↪ Fin (b + v))
    (L : Subgroup (Perm (Fin v))) : Perm (Fin b) × L →* Perm (Fin (b + v)) :=
  (supportChart u).permCongrHom.toMonoidHom.comp <|
    (Perm.sumCongrHom (Fin v) (Fin b)).comp <|
      (L.subtype.prodMap (MonoidHom.id _)).comp MulEquiv.prodComm.toMonoidHom

theorem supportAction_injective {b v : ℕ} (u : Fin v ↪ Fin (b + v))
    (L : Subgroup (Perm (Fin v))) : Function.Injective (supportAction u L) :=
  (supportChart u).permCongrHom.injective.comp <| Perm.sumCongrHom_injective.comp <|
    (Function.Injective.prodMap Subtype.val_injective (fun _ _ h => h)).comp MulEquiv.prodComm.injective

theorem supportAction_apply {b v : ℕ} (u : Fin v ↪ Fin (b + v)) (L : Subgroup (Perm (Fin v)))
    (x : Perm (Fin b) × L) (i : Fin v) : supportAction u L x (u i) = u (x.2.val i) := by
  rw [← supportChart_inl u i, ← supportChart_inl u (x.2.val i)]
  change supportChart u ((Equiv.sumCongr x.2.val x.1) ((supportChart u).symm (supportChart u (.inl i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem supportAction_apply_exterior {b v : ℕ} (u : Fin v ↪ Fin (b+v)) (L : Subgroup (Perm (Fin v)))
    (x : Perm (Fin b) × L) (j : Fin b) :
    supportAction u L x (supportChart u (.inr j)) = supportChart u (.inr (x.1 j)) := by
  change supportChart u ((Equiv.sumCongr x.2.val x.1) ((supportChart u).symm (supportChart u (.inr j)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The elements of the local group that can act with the exterior fixed
pointwise. This is a subgroup of the literal local permutation group. -/
noncomputable def localKernel {n v : ℕ} (H : Subgroup (Perm (Fin n)))
    (u : Fin v ↪ Fin n) (U : Subgroup (Perm (Fin v))) : Subgroup U :=
  H.comap ((Perm.viaEmbeddingHom u).comp U.subtype)

private theorem supportAction_one_exterior {b v : ℕ} (u : Fin v ↪ Fin (b+v))
    (L : Subgroup (Perm (Fin v))) (l : L) :
    supportAction u L (1,l) = Perm.viaEmbeddingHom u l.val := by
  apply Equiv.ext
  intro i
  obtain ⟨x,rfl⟩ := (supportChart u).surjective i
  cases x with
  | inl j =>
    rw [supportChart_inl,supportAction_apply,Perm.viaEmbeddingHom_apply,Perm.viaEmbedding_apply]
  | inr j =>
    rw [supportAction_apply_exterior,Perm.one_apply,Perm.viaEmbeddingHom_apply,
      Perm.viaEmbedding_apply_of_notMem]
    rintro ⟨k,hk⟩
    rw [← supportChart_inl u k] at hk
    exact nomatch ((supportChart u).injective hk)

theorem exists_supportAction {b v : ℕ} (u : Fin v ↪ Fin (b + v)) (L : Subgroup (Perm (Fin v)))
    (g : Perm (Fin (b + v))) (l : L) (hg : ∀ i, g (u i) = u (l.val i)) :
    ∃ k : Perm (Fin b), supportAction u L (k, l) = g := by
  let s := supportChart u
  let p := s.permCongrHom.symm g
  have hin (i : Fin v) : p (.inl i) = .inl (l.val i) := by
    apply s.injective
    change s (s.symm (g (s (.inl i)))) = s (.inl (l.val i))
    rw [Equiv.apply_symm_apply]
    exact hg i
  have hp : p ∈ (Perm.sumCongrHom (Fin v) (Fin b)).range :=
    Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl (by rintro _ ⟨i, rfl⟩; exact ⟨_, (hin i).symm⟩)
  obtain ⟨⟨a, k⟩, he⟩ := hp
  have ha : a = l.val := by
    apply Equiv.ext
    intro i
    apply Sum.inl.inj (β := Fin b)
    exact (congrArg (fun f : Perm (Fin v ⊕ Fin b) => f (.inl i)) he).trans (hin i)
  subst a
  exact ⟨k, (congrArg s.permCongrHom he).trans (s.permCongrHom.apply_symm_apply _)⟩

/-- On specified local labels, a subgroup is determined by its exterior
projection and the fibre over that projection. -/
noncomputable def inducedLocalActionEquiv {b v : ℕ} (u : Fin v ↪ Fin (b + v)) (L : Subgroup (Perm (Fin v))) :
    (Σ J : Subgroup (Perm (Fin b)), OrbitFibre J L) ≃ {H // InducesLocalAction H u L} := by
  classical
  let f := supportAction u L
  let extend (x : Σ J : Subgroup (Perm (Fin b)), OrbitFibre J L) :
      {H // InducesLocalAction H u L} := by
    refine ⟨x.2.val.map f, ?_, ?_⟩
    · rintro _ ⟨y, _, rfl⟩
      exact ⟨y.2, supportAction_apply u L y⟩
    · intro l
      have hl : l ∈ x.2.val.map (MonoidHom.snd ..) := by rw [x.2.property.2]; exact Subgroup.mem_top l
      obtain ⟨y, hy, rfl⟩ := hl
      exact ⟨f y, ⟨y, hy, rfl⟩, supportAction_apply u L y⟩
  have hi : Function.Injective extend := by
    rintro ⟨J, S⟩ ⟨J', T⟩ he
    have hST : S.val = T.val := Subgroup.map_injective (supportAction_injective u L) (congrArg Subtype.val he)
    have hJ := S.property.1.symm.trans ((congrArg (Subgroup.map (MonoidHom.fst ..)) hST).trans T.property.1)
    subst J'
    exact congrArg (Sigma.mk J) (Subtype.ext hST)
  have hs : Function.Surjective extend := by
    rintro ⟨H, hH⟩
    let S := H.comap f
    have htop : S.map (MonoidHom.snd ..) = ⊤ := by
      apply top_unique
      intro l _
      obtain ⟨g, hg, h⟩ := hH.2 l
      obtain ⟨k, hk⟩ := exists_supportAction u L g l h
      exact ⟨(k, l), (show f (k, l) ∈ H from hk ▸ hg), rfl⟩
    refine ⟨⟨S.map (MonoidHom.fst ..), S, rfl, htop⟩, Subtype.ext ?_⟩
    apply Subgroup.map_comap_eq_self
    intro g hg
    obtain ⟨l, h⟩ := hH.1 g hg
    obtain ⟨k, hk⟩ := exists_supportAction u L g l h
    exact ⟨(k, l), hk⟩
  exact Equiv.ofBijective extend ⟨hi,hs⟩

theorem inducedLocalActionEquiv_apply_subgroup {b v : ℕ} (u : Fin v ↪ Fin (b+v))
    (L : Subgroup (Perm (Fin v))) (x : Σ J : Subgroup (Perm (Fin b)), OrbitFibre J L) :
    (inducedLocalActionEquiv u L x).val = x.2.val.map (supportAction u L) := rfl

theorem inducedLocalActionEquiv_localKernel {b v : ℕ} (u : Fin v ↪ Fin (b+v))
    (L : Subgroup (Perm (Fin v))) (x : Σ J : Subgroup (Perm (Fin b)), OrbitFibre J L) :
    localKernel (inducedLocalActionEquiv u L x).val u L = x.2.val.goursatSnd := by
  ext l
  change Perm.viaEmbeddingHom u l.val ∈ (inducedLocalActionEquiv u L x).val ↔ _
  rw [inducedLocalActionEquiv_apply_subgroup, ← supportAction_one_exterior u L l, Subgroup.mem_goursatSnd]
  constructor
  · rintro ⟨p,hp,he⟩
    exact (supportAction_injective u L he) ▸ hp
  · intro h
    exact ⟨(1,l),h,rfl⟩

/-- The exterior subgroup, relabelled through the support chart. -/
noncomputable def inducedExterior {b v : ℕ} (u : Fin v ↪ Fin (b + v))
    (L : Subgroup (Perm (Fin v))) (H : {H // InducesLocalAction H u L}) : Subgroup (Perm (Fin b)) :=
  ((inducedLocalActionEquiv u L).symm H).1

/-- Count the fibres for a specified support and a specified family of
exterior subgroups. -/
theorem card_inducesLocalAction_over {b v : ℕ} (u : Fin v ↪ Fin (b + v)) (L : Subgroup (Perm (Fin v)))
    (P : Subgroup (Perm (Fin b)) → Prop) :
    Nat.card {H : {H // InducesLocalAction H u L} // P (inducedExterior u L H)} =
      ∑ J ∈ @Finset.univ {J : Subgroup (Perm (Fin b)) // P J} (Fintype.ofFinite _),
        Nat.card (OrbitQuotientMap J.val L) := by
  classical
  let e := inducedLocalActionEquiv u L
  let pack : (Σ J : {J : Subgroup (Perm (Fin b)) // P J}, OrbitFibre J.val L) ≃
      {x : Σ J : Subgroup (Perm (Fin b)), OrbitFibre J L // P x.1} :=
    ⟨fun x => ⟨⟨x.1.val,x.2⟩,x.1.property⟩,fun x => ⟨⟨x.val.1,x.property⟩,x.val.2⟩,
      fun _ => rfl,fun _ => rfl⟩
  let E := pack.trans (e.subtypeEquiv (q := fun H => P (inducedExterior u L H)) (fun x => by
    simp only [inducedExterior, e, Equiv.symm_apply_apply]))
  let : Fintype {J : Subgroup (Perm (Fin b)) // P J} := Fintype.ofFinite _
  rw [← Nat.card_congr E, Nat.card_sigma]
  exact Finset.sum_congr rfl fun J _ => (card_orbitQuotientMap_eq_fibre (L := L) J.val).symm

/-- On a specified support the number of subgroups inducing L is the sum of
the numbers of quotient maps, one summand for every possible exterior group. -/
theorem card_inducesLocalAction {b v : ℕ} (u : Fin v ↪ Fin (b + v)) (L : Subgroup (Perm (Fin v))) :
    Nat.card {H // InducesLocalAction H u L} =
      ∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J L) := by
  classical
  rw [← Nat.card_congr (inducedLocalActionEquiv u L), Nat.card_sigma]
  exact Finset.sum_congr rfl fun J _ => (card_orbitQuotientMap_eq_fibre (L := L) J).symm

/-- Count a local action on arbitrary labels by pointing an ordered support. -/
theorem card_subgroups_with_local_action_le_sum (b v : ℕ) (L : Subgroup (Perm (Fin v))) :
    Nat.card {H : Subgroup (Perm (Fin (b + v))) // ∃ u, InducesLocalAction H u L} ≤
      (b+v).descFactorial v * ∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J L) := by
  classical
  let mark (H : {H : Subgroup (Perm (Fin (b + v))) // ∃ u, InducesLocalAction H u L}) :
      Σ u : Fin v ↪ Fin (b + v), {H // InducesLocalAction H u L} :=
    ⟨H.property.choose, H.val, H.property.choose_spec⟩
  have hi : Function.Injective mark := fun _ _ h =>
    Subtype.ext (congrArg (fun x : Σ u : Fin v ↪ Fin (b + v), {H // InducesLocalAction H u L} => x.2.val) h)
  apply (Nat.card_le_card_of_injective mark hi).trans
  simp only [Nat.card_sigma, card_inducesLocalAction, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

/-- Count the marked action over specified exteriors after allowing every
placement of the local labels. -/
theorem card_subgroups_with_local_action_over_le_sum (b v : ℕ) (L : Subgroup (Perm (Fin v)))
    (P : Subgroup (Perm (Fin b)) → Prop) :
    Nat.card {H : Subgroup (Perm (Fin (b+v))) // ∃ u, ∃ hu : InducesLocalAction H u L,
      P (inducedExterior u L ⟨H,hu⟩)} ≤
        (b+v).descFactorial v * ∑ J ∈ @Finset.univ {J : Subgroup (Perm (Fin b)) // P J} (Fintype.ofFinite _),
          Nat.card (OrbitQuotientMap J.val L) := by
  classical
  let mark (H : {H : Subgroup (Perm (Fin (b+v))) // ∃ u, ∃ hu : InducesLocalAction H u L,
      P (inducedExterior u L ⟨H,hu⟩)}) :
      Σ u : Fin v ↪ Fin (b+v), {H : {H // InducesLocalAction H u L} // P (inducedExterior u L H)} :=
    ⟨H.property.choose,⟨H.val,H.property.choose_spec.choose⟩,H.property.choose_spec.choose_spec⟩
  have hi : Function.Injective mark := fun _ _ he => Subtype.ext
    (congrArg (fun x : Σ u : Fin v ↪ Fin (b+v), {H : {H // InducesLocalAction H u L} //
      P (inducedExterior u L H)} => x.2.val.val) he)
  apply (Nat.card_le_card_of_injective mark hi).trans
  simp only [Nat.card_sigma,card_inducesLocalAction_over,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]

/-- Mark a support, then split the exterior groups at fibre size t. This gives
an actual subgroup recurrence with a large-fibre term and the total count in degree b. -/
theorem card_subgroups_with_local_action_le (b v t : ℕ) (L : Subgroup (Perm (Fin v))) :
    Nat.card {H : Subgroup (Perm (Fin (b + v))) // ∃ u, InducesLocalAction H u L} ≤
      (b + v).descFactorial v *
        (t * Nat.card (Subgroup (Perm (Fin b))) + largeOrbitFibreCount b v L t) := by
  classical
  apply (card_subgroups_with_local_action_le_sum b v L).trans
  apply Nat.mul_le_mul_left
  have hsum : t * Nat.card (Subgroup (Perm (Fin b))) = ∑ _ : Subgroup (Perm (Fin b)), t := by
    simp [Nat.card_eq_fintype_card, mul_comm]
  rw [largeOrbitFibreCount, hsum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro J _
  split_ifs <;> omega

end Erdos1162
