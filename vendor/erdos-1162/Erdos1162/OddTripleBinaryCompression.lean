module

public import Erdos1162.RepeatedTriplePacket
public import Erdos1162.TransitiveConstituent
import all Erdos1162.RepeatedTriplePacket
import Mathlib.Tactic.NormNum

/-!
# Binary compression of a single symmetric triple

`singleTripleCompressionHom` replaces a marked full symmetric triple by its sign pair. If the sign
image is a 2-group, `restoreSingleTriple` recovers the subgroup from `singleTripleComparison` and
the ordered support, and `card_hasFullSingleTripleComparison_le` bounds the count with comparator
satisfying `P` by `(b+3)(b+2)(b+1)` times the number of 2-subgroups of `S_{b+2}` satisfying `P`.
`exists_fullSingleTriple_of_marked_binaryExterior` gives this presentation when the marked triple
action is full and every exterior orbit constituent is a 2-group.
-/

public section

open Equiv MulAction
open scoped BigOperators

namespace Erdos1162

/-- The actual action on the single triple is the whole symmetric group. -/
@[expose] def FullSingleTripleProjection {b : ℕ} (S : Subgroup (SymmetricTripleProduct b 1)) : Prop :=
  Function.Surjective (fun s : S => s.val.2 0)

/-- The actual labelled sign-pair action of a single triple and its exterior. -/
noncomputable def singleTripleCompressionHom (b : ℕ) :
    SymmetricTripleProduct b 1 →* Perm (Fin (b+2)) :=
  (realizeTripleSigns b 1).comp (tripleSignMap b 1)

noncomputable def singleTripleComparison {b : ℕ} (S : Subgroup (SymmetricTripleProduct b 1)) :
    Subgroup (Perm (Fin (b+2))) :=
  (S.map (tripleSignMap b 1)).map (realizeTripleSigns b 1)

theorem singleTripleComparison_eq_map {b : ℕ} (S : Subgroup (SymmetricTripleProduct b 1)) :
    singleTripleComparison S = S.map (singleTripleCompressionHom b) :=
  Subgroup.map_map _ _ _

theorem singleTripleComparison_isPGroup {b : ℕ} {S : Subgroup (SymmetricTripleProduct b 1)}
    (h : IsPGroup 2 (S.map (tripleSignMap b 1))) :
    IsPGroup 2 (singleTripleComparison S) :=
  h.map (realizeTripleSigns b 1)

/-- Place the triple on its actual support and retain the original exterior labels. -/
noncomputable abbrev placeSingleTriple {b : ℕ} (u : Fin 3 ↪ Fin (b+3)) :
    SymmetricTripleProduct b 1 →* Perm (Fin (b+3)) :=
  placeSymmetricTriples (b := b) (t := 1) u

/-- A full triple projection forces the original subgroup to contain the
entire ternary kernel when its sign image is binary. -/
theorem singleTripleKernel_le_of_full {b : ℕ} {S : Subgroup (SymmetricTripleProduct b 1)}
    (hB : IsPGroup 2 (S.map (tripleSignMap b 1))) (hfull : FullSingleTripleProjection S) :
    (tripleSignMap b 1).ker ≤ S := by
  let f := tripleSignMap b 1
  let p : SymmetricTripleProduct b 1 →* symmetricBlock 3 :=
    (Pi.evalMonoidHom (fun _ : Fin 1 => symmetricBlock 3) 0).comp (MonoidHom.snd _ _)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hthree : 3 ∣ Nat.card S := by
    have hloc := Subgroup.card_dvd_of_surjective (f := p.domRestrict S) hfull
    have hc : Nat.card (symmetricBlock 3) = 6 := by
      rw [show symmetricBlock 3 = (⊤ : Subgroup (Perm (Fin 3))) from rfl,
        Subgroup.card_top, Nat.card_perm, Nat.card_fin]
      decide
    rw [hc] at hloc
    exact (by decide : 3 ∣ 6).trans hloc
  have hcardIntersection : Nat.card (f.ker.subgroupOf S) = Nat.card (S.subgroupOf f.ker) := by
    calc
      _ = Nat.card (f.ker ⊓ S : Subgroup (SymmetricTripleProduct b 1)) := by
        rw [← Subgroup.subgroupOf_map_subtype, Subgroup.card_subtype]
      _ = Nat.card (S ⊓ f.ker : Subgroup (SymmetricTripleProduct b 1)) := by rw [inf_comm]
      _ = _ := by rw [← Subgroup.subgroupOf_map_subtype, Subgroup.card_subtype]
  have horder : Nat.card (S.subgroupOf f.ker) * Nat.card (S.map f) = Nat.card S := by
    simpa only [MonoidHom.ker_domRestrict, hcardIntersection, MonoidHom.domRestrict_range] using
      Subgroup.card_ker_mul_card_range (f.domRestrict S)
  obtain ⟨k, hk⟩ := hB.exists_card_eq
  change Nat.card (S.map f) = 2^k at hk
  have hn : ¬ 3 ∣ Nat.card (S.map f) := by
    rw [hk]
    intro h
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.prime.dvd_of_dvd_pow h)
  have hd : 3 ∣ Nat.card (S.subgroupOf f.ker) :=
    ((Nat.prime_three.dvd_mul).mp (horder.symm ▸ hthree)).resolve_right hn
  have hker : Nat.card f.ker = 3 := by
    simpa only [f, pow_one] using card_tripleSignMap_ker b 1
  have hcard : Nat.card (S.subgroupOf f.ker) = Nat.card f.ker := by
    apply Nat.dvd_antisymm (Subgroup.card_subgroup_dvd_card _)
    simpa only [hker] using hd
  have htop : S.subgroupOf f.ker = ⊤ := Subgroup.eq_top_of_card_eq _ hcard
  intro x hx
  change x ∈ f.ker at hx
  have hx' : (⟨x, hx⟩ : f.ker) ∈ S.subgroupOf f.ker := by
    rw [htop]
    trivial
  exact hx'

/-- Recover a single full triple from its actual sign-pair comparator and
the original marked support. -/
noncomputable def restoreSingleTriple {b : ℕ} (u : Fin 3 ↪ Fin (b+3))
    (J : Subgroup (Perm (Fin (b+2)))) : Subgroup (Perm (Fin (b+3))) :=
  ((J.comap (realizeTripleSigns b 1)).comap (tripleSignMap b 1)).map (placeSingleTriple u)

theorem restoreSingleTriple_comparison {b : ℕ} (u : Fin 3 ↪ Fin (b+3))
    {S : Subgroup (SymmetricTripleProduct b 1)}
    (hB : IsPGroup 2 (S.map (tripleSignMap b 1))) (hfull : FullSingleTripleProjection S) :
    restoreSingleTriple u (singleTripleComparison S) = S.map (placeSingleTriple u) := by
  rw [restoreSingleTriple, singleTripleComparison,
    Subgroup.comap_map_eq_self_of_injective (realizeTripleSigns_injective b 1),
    Subgroup.comap_map_eq_self (singleTripleKernel_le_of_full hB hfull)]

/-- A single full symmetric triple, with a restriction on the actual
labelled binary comparator. -/
@[expose] def HasFullSingleTripleComparison (b : ℕ) (P : Subgroup (Perm (Fin (b+2))) → Prop)
    (H : Subgroup (Perm (Fin (b+3)))) : Prop :=
  ∃ (u : Fin 3 ↪ Fin (b+3)) (S : Subgroup (SymmetricTripleProduct b 1)),
    IsPGroup 2 (S.map (tripleSignMap b 1)) ∧ FullSingleTripleProjection S ∧
      S.map (placeSingleTriple u) = H ∧ P (singleTripleComparison S)

theorem HasFullSingleTripleComparison.hasBinarySignTriplePacket {b : ℕ}
    {P : Subgroup (Perm (Fin (b+2))) → Prop} {H : Subgroup (Perm (Fin (b+3)))}
    (h : HasFullSingleTripleComparison b P H) : HasBinarySignTriplePacket b 1 H := by
  obtain ⟨u, S, hB, _, he, _⟩ := h
  exact ⟨u, S, hB, he⟩

/-- A marked original triple and its literal binary comparator determine
the original subgroup. The predicate is imposed on that same comparator. -/
theorem card_hasFullSingleTripleComparison_le (b : ℕ)
    (P : Subgroup (Perm (Fin (b+2))) → Prop) :
    Nat.card {H // HasFullSingleTripleComparison b P H} ≤
      (b+3).descFactorial 3 * Nat.card {J : Subgroup (Perm (Fin (b+2))) // IsPGroup 2 J ∧ P J} := by
  classical
  let A := {H // HasFullSingleTripleComparison b P H}
  let B := {J : Subgroup (Perm (Fin (b+2))) // IsPGroup 2 J ∧ P J}
  let Code := (Fin 3 ↪ Fin (b+3)) × B
  let recover (z : Code) := restoreSingleTriple z.1 z.2.val
  have hw (H : A) : ∃ z : Code, recover z = H.val := by
    obtain ⟨u, S, hB, hfull, he, hp⟩ := H.property
    exact ⟨(u, ⟨singleTripleComparison S, singleTripleComparison_isPGroup hB, hp⟩),
      (restoreSingleTriple_comparison u hB hfull).trans he⟩
  have hinj : Function.Injective (fun H : A => (hw H).choose) := fun H J he =>
    Subtype.ext ((hw H).choose_spec.symm.trans ((congrArg recover he).trans (hw J).choose_spec))
  apply (Nat.card_le_card_of_injective _ hinj).trans_eq
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 3 ↪ Fin (b+3)),
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

/-- The original and compressed actions have this same projection on
their exterior coordinates. -/
def singleTripleExterior (b : ℕ) (S : Subgroup (SymmetricTripleProduct b 1)) :
    Subgroup (Perm (Fin b)) :=
  S.map (MonoidHom.fst _ _)

noncomputable def singleTripleSourceExterior {b : ℕ} (u : Fin 3 ↪ Fin (b+3)) :
    Fin b ↪ Fin (b+3) :=
  ⟨fun j => supportChart u (.inr j),
    fun _ _ h => Sum.inr.inj ((supportChart u).injective h)⟩

private def singleTripleComparatorLabel (b : ℕ) : Fin 2 ⊕ Fin b ≃ Fin (b+2) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 2 b))

def singleTripleComparatorExterior (b : ℕ) : Fin b ↪ Fin (b+2) :=
  ⟨fun j => singleTripleComparatorLabel b (.inr j),
    fun _ _ h => Sum.inr.inj ((singleTripleComparatorLabel b).injective h)⟩

def singleTripleComparatorPair (b : ℕ) : Fin 2 ↪ Fin (b+2) :=
  ⟨fun i => singleTripleComparatorLabel b (.inl (equalBlockLabel 2 1 ⟨0, i⟩)),
    fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp ((equalBlockLabel 2 1).injective
      (Sum.inl.inj ((singleTripleComparatorLabel b).injective h)))).2⟩

private theorem placeSingleTriple_exterior {b : ℕ} (u : Fin 3 ↪ Fin (b+3))
    (s : SymmetricTripleProduct b 1) (j : Fin b) :
    placeSingleTriple u s (singleTripleSourceExterior u j) =
      singleTripleSourceExterior u (s.1 j) :=
  supportAction_apply_exterior u (symmetricPacket 3 1).range
    (s.1, ⟨symmetricPacket 3 1 s.2, ⟨s.2, rfl⟩⟩) j

private theorem singleTripleCompression_exterior {b : ℕ} (s : SymmetricTripleProduct b 1)
    (j : Fin b) :
    singleTripleCompressionHom b s (singleTripleComparatorExterior b j) =
      singleTripleComparatorExterior b (s.1 j) := by
  let a (i : Fin 1) := signPairEquiv.symm (symmetricBlockSign 3 (s.2 i))
  let e := singleTripleComparatorLabel b
  change e ((sumCongr (symmetricPacket 2 1 a) s.1) (e.symm (e (.inr j)))) = e (.inr (s.1 j))
  rw [e.symm_apply_apply]
  rfl

private theorem singleTripleCompression_pair {b : ℕ} (s : SymmetricTripleProduct b 1)
    (i : Fin 2) :
    singleTripleCompressionHom b s (singleTripleComparatorPair b i) =
      singleTripleComparatorPair b ((signPairEquiv.symm (symmetricBlockSign 3 (s.2 0))).val i) := by
  let a (j : Fin 1) := signPairEquiv.symm (symmetricBlockSign 3 (s.2 j))
  let e := singleTripleComparatorLabel b
  let z := equalBlockLabel 2 1
  have hp : symmetricPacket 2 1 a (z ⟨0, i⟩) = z ⟨0, (a 0).val i⟩ :=
    labelledPermHom_apply_block z _ 0 i
  change e ((sumCongr (symmetricPacket 2 1 a) s.1) (e.symm (e (.inl (z ⟨0,i⟩))))) =
    e (.inl (z ⟨0, (a 0).val i⟩))
  rw [e.symm_apply_apply]
  exact congrArg (fun j => e (.inl j)) hp

theorem singleTripleSource_inducesExterior {b : ℕ} (u : Fin 3 ↪ Fin (b+3))
    (S : Subgroup (SymmetricTripleProduct b 1)) :
    InducesLocalAction (S.map (placeSingleTriple u)) (singleTripleSourceExterior u)
      (singleTripleExterior b S) := by
  constructor
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨⟨s.1, ⟨s, hs, rfl⟩⟩, placeSingleTriple_exterior u s⟩
  · intro j
    obtain ⟨s, hs, he⟩ := j.property
    change s.1 = j.val at he
    have hm : placeSingleTriple u s ∈ S.map (placeSingleTriple u) :=
      Subgroup.mem_map_of_mem _ hs
    refine ⟨placeSingleTriple u s, hm, fun i => ?_⟩
    rw [placeSingleTriple_exterior, he]

theorem singleTripleComparison_inducesExterior {b : ℕ} (S : Subgroup (SymmetricTripleProduct b 1)) :
    InducesLocalAction (singleTripleComparison S) (singleTripleComparatorExterior b)
      (singleTripleExterior b S) := by
  rw [singleTripleComparison_eq_map]
  constructor
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨⟨s.1, ⟨s, hs, rfl⟩⟩, singleTripleCompression_exterior s⟩
  · intro j
    obtain ⟨s, hs, he⟩ := j.property
    change s.1 = j.val at he
    refine ⟨singleTripleCompressionHom b s, ⟨s, hs, rfl⟩, fun i => ?_⟩
    rw [singleTripleCompression_exterior, he]

/-- The compressed two labels carry the full sign action of the original
triple. -/
theorem singleTripleComparison_inducesPair {b : ℕ} {S : Subgroup (SymmetricTripleProduct b 1)}
    (hfull : FullSingleTripleProjection S) :
    InducesLocalAction (singleTripleComparison S) (singleTripleComparatorPair b)
      (symmetricBlock 2) := by
  rw [singleTripleComparison_eq_map]
  constructor
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨signPairEquiv.symm (symmetricBlockSign 3 (s.2 0)), singleTripleCompression_pair s⟩
  · intro p
    obtain ⟨q, hq⟩ := symmetricBlockSign_surjective 3 (signPairEquiv p)
    obtain ⟨s, hs⟩ := hfull q
    change s.val.2 0 = q at hs
    refine ⟨singleTripleCompressionHom b s.val, ⟨s.val, s.property, rfl⟩, ?_⟩
    intro i
    rw [singleTripleCompression_pair, hs, hq, signPairEquiv.symm_apply_apply]

theorem singleTripleSourceExterior_notMem_marker {b : ℕ} (u : Fin 3 ↪ Fin (b+3))
    (j : Fin b) : singleTripleSourceExterior u j ∉ Set.range u := by
  rintro ⟨i, hi⟩
  exact nomatch ((supportChart u).injective ((supportChart_inl u i).trans hi))

theorem singleTripleSource_marker_or_exterior {b : ℕ} (u : Fin 3 ↪ Fin (b+3))
    (x : Fin (b+3)) :
    x ∈ Set.range u ∨ x ∈ Set.range (singleTripleSourceExterior u) := by
  obtain ⟨i | j, rfl⟩ := (supportChart u).surjective x
  · exact Or.inl ⟨i, (supportChart_inl u i).symm⟩
  · exact Or.inr ⟨j, rfl⟩

theorem singleTripleComparatorExterior_notMem_pair (b : ℕ) (j : Fin b) :
    singleTripleComparatorExterior b j ∉ Set.range (singleTripleComparatorPair b) := by
  rintro ⟨i, hi⟩
  exact nomatch ((singleTripleComparatorLabel b).injective hi)

theorem singleTripleComparator_pair_or_exterior (b : ℕ) (x : Fin (b+2)) :
    x ∈ Set.range (singleTripleComparatorPair b) ∨
      x ∈ Set.range (singleTripleComparatorExterior b) := by
  obtain ⟨i | j, rfl⟩ := (singleTripleComparatorLabel b).surjective x
  · obtain ⟨⟨c, k⟩, rfl⟩ := (equalBlockLabel 2 1).surjective i
    have hc : c = 0 := Subsingleton.elim _ _
    subst c
    exact Or.inl ⟨k, rfl⟩
  · exact Or.inr ⟨j, rfl⟩

private theorem equalBlockLabel_three_one (i : Fin 3) :
    equalBlockLabel 3 1 ⟨0, i⟩ = i := by
  apply Fin.ext
  change i.val + 3 * 0 = i.val
  simp

private theorem symmetricPacket_single_const (p : symmetricBlock 3) :
    symmetricPacket 3 1 (fun _ => p) = p.val := by
  apply Equiv.ext
  intro i
  have h := labelledPermHom_apply_block (equalBlockLabel 3 1)
    (blockMap (fun _ : Fin 1 => (symmetricBlock 3).subtype) (fun _ => p)) 0 i
  change symmetricPacket 3 1 (fun _ => p) (equalBlockLabel 3 1 ⟨0,i⟩) =
    equalBlockLabel 3 1 ⟨0,p.val i⟩ at h
  simpa only [equalBlockLabel_three_one] using h

private theorem placeSingleTriple_const {b : ℕ} (u : Fin 3 ↪ Fin (b+3))
    (k : Perm (Fin b)) (p : symmetricBlock 3) :
    placeSingleTriple u (k, fun _ => p) = supportAction u (symmetricBlock 3) (k, p) := by
  change (supportChart u).permCongrHom
      (sumCongr (symmetricPacket 3 1 (fun _ => p)) k) =
    (supportChart u).permCongrHom (sumCongr p.val k)
  rw [symmetricPacket_single_const]

/-- A marked full triple gives a presentation of the original subgroup and
a surjective triple coordinate in that presentation. -/
theorem exists_fullSingleTriple_of_marked {b : ℕ}
    (H : Subgroup (Perm (Fin (b+3)))) (u : Fin 3 ↪ Fin (b+3))
    (hu : InducesLocalAction H u (symmetricBlock 3)) :
    ∃ S : Subgroup (SymmetricTripleProduct b 1),
      FullSingleTripleProjection S ∧ S.map (placeSingleTriple u) = H := by
  let S := H.comap (placeSingleTriple u)
  refine ⟨S, ?_, ?_⟩
  · intro p
    obtain ⟨g, hg, hgp⟩ := hu.2 p
    obtain ⟨k, hk⟩ := exists_supportAction u (symmetricBlock 3) g p hgp
    have hplace : placeSingleTriple u (k, fun _ => p) ∈ H := by
      rw [placeSingleTriple_const, hk]
      exact hg
    exact ⟨⟨(k, fun _ => p), hplace⟩, rfl⟩
  · ext g
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact hs
    · intro hg
      obtain ⟨p, hp⟩ := hu.1 g hg
      obtain ⟨k, hk⟩ := exists_supportAction u (symmetricBlock 3) g p hp
      have hplace := (placeSingleTriple_const u k p).trans hk
      exact ⟨(k, fun _ => p), show placeSingleTriple u (k, fun _ => p) ∈ H from
        hplace.symm ▸ hg, hplace⟩

/-- Binaryity of the actual exterior orbit factors makes the joint exterior
projection a two-group. -/
theorem singleTripleExterior_isPGroup_of_binary_orbits {b : ℕ}
    {H : Subgroup (Perm (Fin (b+3)))} (u : Fin 3 ↪ Fin (b+3))
    (S : Subgroup (SymmetricTripleProduct b 1)) (he : S.map (placeSingleTriple u) = H)
    (hExterior : ∀ j : Fin b, IsPGroup 2 (transitiveConstituent H
      (Quotient.mk'' (singleTripleSourceExterior u j)))) :
    IsPGroup 2 (singleTripleExterior b S) := by
  classical
  intro q
  obtain ⟨s, hs, hq⟩ := q.property
  change s.1 = q.val at hq
  let g : H := ⟨placeSingleTriple u s, by rw [← he]; exact ⟨s, hs, rfl⟩⟩
  let o (j : Fin b) : orbitRel.Quotient H (Fin (b+3)) :=
    Quotient.mk'' (singleTripleSourceExterior u j)
  let ρ (j : Fin b) := toTransitiveConstituent H (o j)
  choose k hk using fun j : Fin b => hExterior j (ρ j g)
  let K := ∑ j : Fin b, k j
  refine ⟨K, Subtype.ext ?_⟩
  change q.val^(2^K) = 1
  rw [← hq]
  apply Equiv.ext
  intro j
  let x := singleTripleSourceExterior u j
  let y : (o j).orbit := ⟨x, orbitRel.Quotient.mem_orbit.mpr rfl⟩
  have hle : k j ≤ K := Finset.single_le_sum (fun i _ => Nat.zero_le (k i)) (Finset.mem_univ j)
  have hpow : ρ j g ^ (2^K) = 1 := by
    rw [(Nat.add_sub_of_le hle).symm, pow_add, pow_mul, hk j, one_pow]
  have hfix : (g.val^(2^K)) x = x := by
    have hh := (map_pow (ρ j) g (2^K)).trans hpow
    have h := congrArg (fun z : transitiveConstituent H (o j) => (z.val y).val) hh
    change (g^(2^K) : H).val x = x at h
    simpa only [Subgroup.coe_pow] using h
  have hplaced : (g.val^(2^K)) x = singleTripleSourceExterior u ((s.1^(2^K)) j) := by
    change (placeSingleTriple u s ^ (2^K)) _ = _
    rw [← map_pow]
    exact placeSingleTriple_exterior u (s^(2^K)) j
  exact (singleTripleSourceExterior u).injective (hplaced.symm.trans hfix)

private theorem singleTripleSign_square (v : Multiplicative (Fin 1 → ZMod 2)) : v^2 = 1 := by
  rw [pow_two]
  apply Multiplicative.toAdd.injective
  funext i
  exact (by decide : ∀ a : ZMod 2, a+a=0) (v.toAdd i)

/-- The sign coordinate adds only a factor of exponent two to the binary
exterior action. -/
theorem singleTripleSignImage_isPGroup_of_exterior {b : ℕ}
    (S : Subgroup (SymmetricTripleProduct b 1)) (hExterior : IsPGroup 2 (singleTripleExterior b S)) :
    IsPGroup 2 (S.map (tripleSignMap b 1)) := by
  intro q
  obtain ⟨s, hs, hq⟩ := q.property
  obtain ⟨k, hk⟩ := hExterior ⟨s.1, ⟨s, hs, rfl⟩⟩
  refine ⟨k+1, Subtype.ext ?_⟩
  change q.val^(2^(k+1)) = 1
  rw [← hq]
  apply Prod.ext
  · have h := congrArg Subtype.val hk
    change s.1^(2^k) = 1 at h
    change s.1^(2^(k+1)) = 1
    rw [show (2:ℕ)^(k+1) = 2^k * 2 from pow_succ _ _, pow_mul, h, one_pow]
  · funext i
    change (symmetricBlockSign 3 (s.2 i))^(2^(k+1)) = 1
    rw [show (2:ℕ)^(k+1) = 2 * 2^k from pow_succ' _ _, pow_mul, singleTripleSign_square, one_pow]

/-- A marked full triple with binary exterior orbits has an exact original
presentation and a binary sign-pair comparator. -/
theorem exists_fullSingleTriple_of_marked_binaryExterior {b : ℕ}
    (H : Subgroup (Perm (Fin (b+3)))) (u : Fin 3 ↪ Fin (b+3))
    (hu : InducesLocalAction H u (symmetricBlock 3))
    (hExterior : ∀ j : Fin b, IsPGroup 2 (transitiveConstituent H
      (Quotient.mk'' (singleTripleSourceExterior u j)))) :
    ∃ S : Subgroup (SymmetricTripleProduct b 1), IsPGroup 2 (S.map (tripleSignMap b 1)) ∧
      FullSingleTripleProjection S ∧ S.map (placeSingleTriple u) = H := by
  obtain ⟨S, hfull, he⟩ := exists_fullSingleTriple_of_marked H u hu
  exact ⟨S, singleTripleSignImage_isPGroup_of_exterior S
    (singleTripleExterior_isPGroup_of_binary_orbits u S he hExterior), hfull, he⟩

end Erdos1162
