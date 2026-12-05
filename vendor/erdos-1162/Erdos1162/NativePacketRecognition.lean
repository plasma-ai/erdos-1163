module

public import Erdos1162.EvenNativeFrontierPredicates
public import Erdos1162.MixedPacketFrontier
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.NormNum

/-!
# Recognition of native mixed packets

Defines `Covered` by requiring every orbit action to be a 2-group, the full symmetric triple, the
cyclic triple (`CyclicOrbit`) or the alternating quadruple (`AlternatingOrbit`).
`fits_or_hasMixedPacketOrbits` shows that a covered subgroup either fits the native marker profile
or has a native mixed packet formed from its cyclic triples and alternating quadruples, with the
binary orbits and full symmetric triples in the exterior.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Equiv MulAction
open scoped BigOperators

namespace Erdos1162.NativePacketRecognition

private abbrev TernaryCyclic := Multiplicative (ZMod 3)

private abbrev ternaryRegularAction := (MulAction.toPermHom TernaryCyclic TernaryCyclic).range

private def ternaryRegularEquiv : TernaryCyclic ≃* ternaryRegularAction :=
  MonoidHom.ofInjective (MulAction.toPerm_injective (α := TernaryCyclic) (β := TernaryCyclic))

private abbrev relabelSubgroup {X Y : Type} (e : X ≃ Y) (G : Subgroup (Perm X)) :=
  G.map e.permCongrHom.toMonoidHom

private noncomputable def packetLabels (c t : ℕ) : PacketPoints c t ≃ Fin (3*c+4*t) := by
  classical
  exact Fintype.equivFinOfCardEq (by
    change Fintype.card ((Fin c × ZMod 3) ⊕ (Fin t × Fin 4)) = _
    simp [Nat.mul_comm])

private def packetAction {c t : ℕ} (p : MixedTernaryPacket c t) : PacketPoints c t → PacketPoints c t :=
  fun a => match a with
    | .inl (i,x) => .inl (i,p.1 i*x)
    | .inr (i,x) => .inr (i,(p.2 i).val x)

private theorem packetPerm_on_labels {c t : ℕ} (p : MixedTernaryPacket c t) (a : PacketPoints c t) :
    packetPerm c t p (packetLabels c t a) = packetLabels c t (packetAction p a) := by
  change packetLabels c t ((Equiv.sumCongr
    (Equiv.prodCongrRight fun i => MulAction.toPerm (p.1 i))
    (Equiv.prodCongrRight fun i => (p.2 i).val))
      ((packetLabels c t).symm (packetLabels c t a))) = _
  rw [Equiv.symm_apply_apply]
  rcases a with ⟨i,x⟩ | ⟨i,x⟩ <;> rfl

private theorem exterior_point_not_mem {b v : ℕ} (u : Fin v ↪ Fin (b+v)) (j : Fin b) :
    supportChart u (.inr j) ∉ Set.range u := by
  rintro ⟨i,hi⟩
  rw [← supportChart_inl u i] at hi
  have h : (Sum.inl i : Fin v ⊕ Fin b) = Sum.inr j := (supportChart u).injective hi
  cases h

/-- Full packet restrictions and a faithful exterior restriction chart give
the literal placed packet, retaining every correlation between orbits. -/
private theorem mixed_packet_of_restrictions {n b c t : ℕ} (H : Subgroup (Perm (Fin n)))
    (hn : b+(3*c+4*t)=n) (hw : 0 < 3*c+4*t) (u : Fin (3*c+4*t) ↪ Fin n)
    (p : H →* MixedTernaryPacket c t)
    (hact : ∀ (h : H) i, h.val (u i) = u (packetPerm c t (p h) i))
    (hc : ∀ i : Fin c, Function.Surjective (fun h => (p h).1 i))
    (ht : ∀ i : Fin t, Function.Surjective (fun h => (p h).2 i))
    {F : Type} [Group F] (hF : IsPGroup 2 F) {g : ℕ}
    (r : H →* F × (Fin g → Perm (Fin 3)))
    (hr : ∀ i : Fin g, Function.Surjective (fun h => (r h).2 i))
    (hfix : ∀ h : H, r h = 1 ↔ ∀ x ∉ Set.range u, h.val x = x) :
    HasNativeMixedPacketOrbits H := by
  classical
  subst n
  let L := (packetPerm c t).range
  let lp (h : H) : L := (packetPerm c t).rangeRestrict (p h)
  have lift (h : H) : ∃ k : Perm (Fin b), supportAction u L (k,lp h) = h.val :=
    exists_supportAction u L h.val (lp h) (hact h)
  let ext (h : H) := (lift h).choose
  let s := supportChart u
  have hext (h : H) (j : Fin b) : h.val (s (.inr j)) = s (.inr (ext h j)) := by
    rw [← (lift h).choose_spec]
    exact supportAction_apply_exterior u L (ext h,lp h) j
  let φ : H →* Perm (Fin b) := {
    toFun := ext
    map_one' := by
      apply Equiv.ext
      intro j
      apply Sum.inr.inj (α := Fin (3*c+4*t))
      apply s.injective
      exact (hext 1 j).symm
    map_mul' x y := by
      apply Equiv.ext
      intro j
      apply Sum.inr.inj (α := Fin (3*c+4*t))
      apply s.injective
      change s (.inr (ext (x*y) j)) = s (.inr (ext x (ext y j)))
      calc
        _ = (x*y).val (s (.inr j)) := (hext (x*y) j).symm
        _ = x.val (y.val (s (.inr j))) := rfl
        _ = x.val (s (.inr (ext y j))) := congrArg x.val (hext y j)
        _ = _ := hext x (ext y j) }
  have exterior_fixed (h : H) : φ h = 1 ↔ ∀ x ∉ Set.range u, h.val x = x := by
    constructor
    · intro hh x hx
      obtain ⟨i|j,rfl⟩ := s.surjective x
      · exact (hx ⟨i,rfl⟩).elim
      · change ext h = 1 at hh
        rw [hext,hh,Perm.one_apply]
    · intro hh
      apply Equiv.ext
      intro j
      change ext h j = j
      apply Sum.inr.inj (α := Fin (3*c+4*t))
      apply s.injective
      exact (hext h j).symm.trans (hh _ (exterior_point_not_mem u j))
  let J := φ.range
  let π : H →* J := φ.rangeRestrict
  have hs : Function.Surjective π := φ.rangeRestrict_surjective
  have hker : π.ker = r.ker := by
    ext h
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
    have hπ : π h = 1 ↔ φ h = 1 :=
      ⟨congrArg Subtype.val,fun he => Subtype.ext he⟩
    rw [hπ,exterior_fixed,hfix]
  let q : J →* F × (Fin g → Perm (Fin 3)) := π.liftOfSurjective hs ⟨r,hker.le⟩
  have hq (h : H) : q (π h) = r h := by
    simp only [q,MonoidHom.liftOfSurjective,MonoidHom.liftOfRightInverse_comp_apply]
  have hq_inj : Function.Injective q := by
    apply (MonoidHom.ker_eq_bot_iff q).mp
    apply bot_unique
    intro x hx
    obtain ⟨h,rfl⟩ := hs x
    apply Subgroup.mem_bot.mpr
    have hh : h ∈ r.ker := MonoidHom.mem_ker.mpr ((hq h).symm.trans (MonoidHom.mem_ker.mp hx))
    rw [← hker] at hh
    exact MonoidHom.mem_ker.mp hh
  have hJ : BinaryTripleExterior J := ⟨F,inferInstance,hF,g,q,hq_inj,fun i σ => by
    obtain ⟨h,hh⟩ := hr i σ
    exact ⟨π h,by simpa only [hq] using hh⟩⟩
  let m := π.prod p
  have hm : (placePacket u J).comp m = H.subtype := by
    apply MonoidHom.ext
    intro h
    exact (lift h).choose_spec
  refine ⟨b,c,t,rfl,hw,u,J,hJ,m.range,?_,?_,?_,?_⟩
  · intro j
    obtain ⟨h,rfl⟩ := hs j
    exact ⟨m.rangeRestrict h,rfl⟩
  · intro i x
    obtain ⟨h,rfl⟩ := hc i x
    exact ⟨m.rangeRestrict h,rfl⟩
  · intro i x
    obtain ⟨h,rfl⟩ := ht i x
    exact ⟨m.rangeRestrict h,rfl⟩
  · rw [← MonoidHom.range_comp,hm,Subgroup.range_subtype]

/-- A literal natural cyclic triple, on its actual orbit. -/
def CyclicOrbit {n : ℕ} (H : Subgroup (Perm (Fin n)))
    (o : orbitRel.Quotient H (Fin n)) : Prop :=
  ∃ e : Multiplicative (ZMod 3) ≃ o.orbit,
    ((MulAction.toPermHom (Multiplicative (ZMod 3)) (Multiplicative (ZMod 3))).range.map
      e.permCongrHom.toMonoidHom) = transitiveConstituent H o

/-- A literal natural alternating quadruple, on its actual orbit. -/
def AlternatingOrbit {n : ℕ} (H : Subgroup (Perm (Fin n)))
    (o : orbitRel.Quotient H (Fin n)) : Prop :=
  ∃ e : Fin 4 ≃ o.orbit,
    (alternatingGroup (Fin 4)).map e.permCongrHom.toMonoidHom = transitiveConstituent H o

private theorem cyclic_alternating_disjoint {n : ℕ} (H : Subgroup (Perm (Fin n)))
    (o : orbitRel.Quotient H (Fin n)) (hc : CyclicOrbit H o) (ha : AlternatingOrbit H o) :
    False := by
  obtain ⟨c,_⟩ := hc
  obtain ⟨a,_⟩ := ha
  have h := (Nat.card_congr c).trans (Nat.card_congr a).symm
  rw [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod,Nat.card_fin] at h
  exact (by decide : ¬ (3 : ℕ) = 4) h

private def localChartEquiv {n : ℕ} (H : Subgroup (Perm (Fin n)))
    (o : orbitRel.Quotient H (Fin n)) {Y : Type} (e : Y ≃ o.orbit) (P : Subgroup (Perm Y))
    (he : relabelSubgroup e P = transitiveConstituent H o) :
    P ≃* transitiveConstituent H o :=
  (P.equivMapOfInjective e.permCongrHom.toMonoidHom e.permCongrHom.injective).trans
    (MulEquiv.subgroupCongr he)

private def chartedProjection {n : ℕ} (H : Subgroup (Perm (Fin n)))
    (o : orbitRel.Quotient H (Fin n)) {Y : Type} (e : Y ≃ o.orbit) (P : Subgroup (Perm Y))
    (he : relabelSubgroup e P = transitiveConstituent H o) : H →* P :=
  (localChartEquiv H o e P he).symm.toMonoidHom.comp (toTransitiveConstituent H o)

private theorem chartedProjection_apply {n : ℕ} (H : Subgroup (Perm (Fin n)))
    (o : orbitRel.Quotient H (Fin n)) {Y : Type} (e : Y ≃ o.orbit) (P : Subgroup (Perm Y))
    (he : relabelSubgroup e P = transitiveConstituent H o) (h : H) (x : Y) :
    h.val (e x).val = (e ((chartedProjection H o e P he h).val x)).val := by
  let E := localChartEquiv H o e P he
  have hp : e.permCongr (chartedProjection H o e P he h).val =
      (toTransitiveConstituent H o h).val := congrArg Subtype.val (E.apply_symm_apply (toTransitiveConstituent H o h))
  have hx := congrArg (fun g : Perm o.orbit => (g (e x)).val) hp
  change (e.permCongr (chartedProjection H o e P he h).val (e x)).val = h.val (e x).val at hx
  simpa only [Equiv.permCongr_apply,Equiv.symm_apply_apply] using hx.symm

private theorem chartedProjection_surjective {n : ℕ} (H : Subgroup (Perm (Fin n)))
    (o : orbitRel.Quotient H (Fin n)) {Y : Type} (e : Y ≃ o.orbit) (P : Subgroup (Perm Y))
    (he : relabelSubgroup e P = transitiveConstituent H o) :
    Function.Surjective (chartedProjection H o e P he) :=
  (localChartEquiv H o e P he).symm.surjective.comp (toTransitiveConstituent_surjective o)

/-- The four allowed literal orbit restrictions. -/
def Covered {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∀ o : orbitRel.Quotient H (Fin n),
    IsPGroup 2 (transitiveConstituent H o) ∨
      IsFullThreePointOrbit o ∨
      CyclicOrbit H o ∨ AlternatingOrbit H o

/-- Collect every literal cyclic triple and alternating quadruple into one
packet. The other orbits give precisely the binary and symmetric exterior. -/
theorem fits_or_hasMixedPacketOrbits {n : ℕ} (H : Subgroup (Perm (Fin n))) (hcover : Covered H) :
    FitsNativeMarkerProfile H ∨ HasNativeMixedPacketOrbits H := by
  classical
  by_cases hnone : ∀ o, ¬ CyclicOrbit H o ∧ ¬ AlternatingOrbit H o
  · left
    intro o
    rcases hcover o with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact ((hnone o).1 h).elim
    · exact ((hnone o).2 h).elim
  right
  let O := orbitRel.Quotient H (Fin n)
  let image (o : O) := transitiveConstituent H o
  let C := {o : O // CyclicOrbit H o}
  let A := {o : O // AlternatingOrbit H o}
  let B := {o : O // ¬ CyclicOrbit H o ∧ ¬ AlternatingOrbit H o ∧ IsPGroup 2 (image o)}
  let M := {o : O // ¬ CyclicOrbit H o ∧ ¬ AlternatingOrbit H o ∧ ¬ IsPGroup 2 (image o)}
  let c := Nat.card C
  let t := Nat.card A
  let g := Nat.card M
  let ci : Fin c ≃ C := (Finite.equivFin C).symm
  let ai : Fin t ≃ A := (Finite.equivFin A).symm
  let mi : Fin g ≃ M := (Finite.equivFin M).symm
  have hw : 0 < 3*c+4*t := by
    by_contra! hz
    apply hnone
    intro o
    constructor
    · intro ho
      let : Nonempty C := ⟨⟨o,ho⟩⟩
      have hp : 0 < c := Nat.card_pos
      omega
    · intro ho
      let : Nonempty A := ⟨⟨o,ho⟩⟩
      have hp : 0 < t := Nat.card_pos
      omega
  have hmarker (o : M) :
      ∃ e : Fin 3 ≃ o.val.orbit, relabelSubgroup e (symmetricBlock 3) = image o.val := by
    rcases hcover o.val with h | h | h | h
    · exact (o.property.2.2 h).elim
    · exact (isFullThreePointOrbit_iff_relabel o.val).mp h
    · exact (o.property.1 h).elim
    · exact (o.property.2.1 h).elim
  choose ce hce using fun i : Fin c => (ci i).property
  choose ae hae using fun i : Fin t => (ai i).property
  choose me hme using fun i : Fin g => hmarker (mi i)
  let label (x : Fin n) : O := Quotient.mk'' x
  let points : PacketPoints c t → Fin n
    | .inl (i,x) => (ce i x).val
    | .inr (i,x) => (ae i x).val
  have pointC (i : Fin c) (x : TernaryCyclic) : label (points (.inl (i,x))) = (ci i).val :=
    MulAction.orbitRel.Quotient.mem_orbit.mp (ce i x).property
  have pointA (i : Fin t) (x : Fin 4) : label (points (.inr (i,x))) = (ai i).val :=
    MulAction.orbitRel.Quotient.mem_orbit.mp (ae i x).property
  have hpoints : Function.Injective points := by
    rintro (⟨i,x⟩ | ⟨i,x⟩) (⟨j,y⟩ | ⟨j,y⟩) he
    · have hij := (pointC i x).symm.trans ((congrArg label he).trans (pointC j y))
      obtain rfl : i = j := ci.injective (Subtype.ext hij)
      have hxy : x = y := (ce i).injective (Subtype.ext he)
      exact congrArg (fun z => Sum.inl (i,z)) hxy
    · have hij := (pointC i x).symm.trans ((congrArg label he).trans (pointA j y))
      have ha : AlternatingOrbit H (ci i).val := by rw [hij]; exact (ai j).property
      exact (cyclic_alternating_disjoint H _ (ci i).property ha).elim
    · have hij := (pointC j y).symm.trans ((congrArg label he.symm).trans (pointA i x))
      have ha : AlternatingOrbit H (ci j).val := by rw [hij]; exact (ai i).property
      exact (cyclic_alternating_disjoint H _ (ci j).property ha).elim
    · have hij := (pointA i x).symm.trans ((congrArg label he).trans (pointA j y))
      obtain rfl : i = j := ai.injective (Subtype.ext hij)
      have hxy : x = y := (ae i).injective (Subtype.ext he)
      exact congrArg (fun z => Sum.inr (i,z)) hxy
  let E := packetLabels c t
  let u : Fin (3*c+4*t) ↪ Fin n := E.symm.toEmbedding.trans ⟨points,hpoints⟩
  have hRange (x : Fin n) : x ∈ Set.range u ↔ CyclicOrbit H (label x) ∨ AlternatingOrbit H (label x) := by
    constructor
    · rintro ⟨j,rfl⟩
      change CyclicOrbit H (label (points (E.symm j))) ∨ AlternatingOrbit H (label (points (E.symm j)))
      rcases hj : E.symm j with ⟨i,y⟩ | ⟨i,y⟩
      · exact Or.inl (by rw [pointC]; exact (ci i).property)
      · exact Or.inr (by rw [pointA]; exact (ai i).property)
    · rintro (hx | hx)
      · let i := ci.symm ⟨label x,hx⟩
        have hi : (ci i).val = label x := congrArg Subtype.val (ci.apply_symm_apply ⟨label x,hx⟩)
        let y : (ci i).val.orbit := ⟨x,MulAction.orbitRel.Quotient.mem_orbit.mpr hi.symm⟩
        obtain ⟨z,hz⟩ := (ce i).surjective y
        refine ⟨E (.inl (i,z)),?_⟩
        change points (E.symm (E (.inl (i,z)))) = x
        rw [Equiv.symm_apply_apply]
        exact congrArg Subtype.val hz
      · let i := ai.symm ⟨label x,hx⟩
        have hi : (ai i).val = label x := congrArg Subtype.val (ai.apply_symm_apply ⟨label x,hx⟩)
        let y : (ai i).val.orbit := ⟨x,MulAction.orbitRel.Quotient.mem_orbit.mpr hi.symm⟩
        obtain ⟨z,hz⟩ := (ae i).surjective y
        refine ⟨E (.inr (i,z)),?_⟩
        change points (E.symm (E (.inr (i,z)))) = x
        rw [Equiv.symm_apply_apply]
        exact congrArg Subtype.val hz
  have outside (o : O) (hc : ¬ CyclicOrbit H o) (ha : ¬ AlternatingOrbit H o) (x : o.orbit) :
      x.val ∉ Set.range u := by
    intro hx
    have h := (hRange x.val).mp hx
    have he : label x.val = o := MulAction.orbitRel.Quotient.mem_orbit.mp x.property
    rw [he] at h
    exact h.elim hc ha
  let pC (i : Fin c) : H →* TernaryCyclic :=
    ternaryRegularEquiv.symm.toMonoidHom.comp
      (chartedProjection H (ci i).val (ce i) ternaryRegularAction (hce i))
  let pA (i : Fin t) : H →* alternatingGroup (Fin 4) :=
    chartedProjection H (ai i).val (ae i) (alternatingGroup (Fin 4)) (hae i)
  let p : H →* MixedTernaryPacket c t := (MonoidHom.pi pC).prod (MonoidHom.pi pA)
  have hc (i : Fin c) : Function.Surjective (fun h => (p h).1 i) :=
    ternaryRegularEquiv.symm.surjective.comp
      (chartedProjection_surjective H (ci i).val (ce i) _ (hce i))
  have ha (i : Fin t) : Function.Surjective (fun h => (p h).2 i) :=
    chartedProjection_surjective H (ai i).val (ae i) _ (hae i)
  have hact (h : H) (j : Fin (3*c+4*t)) :
      h.val (u j) = u (packetPerm c t (p h) j) := by
    obtain ⟨z,rfl⟩ := E.surjective j
    rw [packetPerm_on_labels]
    change h.val (points (E.symm (E z))) = points (E.symm (E (packetAction (p h) z)))
    simp only [Equiv.symm_apply_apply]
    rcases z with ⟨i,x⟩ | ⟨i,x⟩
    · have he : MulAction.toPerm (pC i h) =
          (chartedProjection H (ci i).val (ce i) ternaryRegularAction (hce i) h).val :=
        congrArg Subtype.val (ternaryRegularEquiv.apply_symm_apply _)
      have hlocal := chartedProjection_apply H (ci i).val (ce i) ternaryRegularAction (hce i) h x
      change h.val (ce i x).val = (ce i (pC i h*x)).val
      rw [← he] at hlocal
      exact hlocal
    · exact chartedProjection_apply H (ai i).val (ae i) (alternatingGroup (Fin 4)) (hae i) h x
  let : Fintype B := Fintype.ofFinite B
  let F := (i : B) → image i.val
  have hF : IsPGroup 2 F := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    choose d hd using fun i : B => (i.property.2.2).exists_card_eq
    apply IsPGroup.iff_card.mpr
    refine ⟨∑ i, d i,?_⟩
    rw [Nat.card_pi]
    simp_rw [hd]
    rw [Finset.prod_pow_eq_pow_sum]
  let rB : H →* F := MonoidHom.pi fun i : B => toTransitiveConstituent H i.val
  let rM (i : Fin g) : H →* Perm (Fin 3) := (symmetricBlock 3).subtype.comp
    (chartedProjection H (mi i).val (me i) (symmetricBlock 3) (hme i))
  let r : H →* F × (Fin g → Perm (Fin 3)) := rB.prod (MonoidHom.pi rM)
  have hr (i : Fin g) : Function.Surjective (fun h => (r h).2 i) := by
    intro σ
    obtain ⟨h,hh⟩ := chartedProjection_surjective H (mi i).val (me i) (symmetricBlock 3) (hme i)
      ⟨σ,Subgroup.mem_top σ⟩
    exact ⟨h,congrArg Subtype.val hh⟩
  have hfix (h : H) : r h = 1 ↔ ∀ x ∉ Set.range u, h.val x = x := by
    constructor
    · intro he x hx
      let o := label x
      have hnC : ¬ CyclicOrbit H o := fun hh => hx ((hRange x).mpr (Or.inl hh))
      have hnA : ¬ AlternatingOrbit H o := fun hh => hx ((hRange x).mpr (Or.inr hh))
      by_cases hb : IsPGroup 2 (image o)
      · let i : B := ⟨o,hnC,hnA,hb⟩
        let y : o.orbit := ⟨x,MulAction.orbitRel.Quotient.mem_orbit.mpr rfl⟩
        exact congrArg (fun f : F × (Fin g → Perm (Fin 3)) => ((f.1 i).val y).val) he
      · let j : M := ⟨o,hnC,hnA,hb⟩
        obtain ⟨i,hi⟩ := mi.surjective j
        have hlabel : (mi i).val = label x := congrArg Subtype.val hi
        let y : (mi i).val.orbit := ⟨x,MulAction.orbitRel.Quotient.mem_orbit.mpr hlabel.symm⟩
        obtain ⟨z,hz⟩ := (me i).surjective y
        have hp : rM i h = 1 := congrArg (fun f : F × (Fin g → Perm (Fin 3)) => f.2 i) he
        have hlocal := chartedProjection_apply H (mi i).val (me i) (symmetricBlock 3) (hme i) h z
        change h.val (me i z).val = (me i ((rM i h) z)).val at hlocal
        rw [hp,Perm.one_apply,hz] at hlocal
        exact hlocal
    · intro he
      apply Prod.ext <;> funext i
      · apply Subtype.ext
        apply Equiv.ext
        intro y
        apply Subtype.ext
        exact he y.val (outside i.val i.property.1 i.property.2.1 y)
      · apply Equiv.ext
        intro z
        apply (me i).injective
        apply Subtype.ext
        have hlocal := chartedProjection_apply H (mi i).val (me i) (symmetricBlock 3) (hme i) h z
        exact hlocal.symm.trans (he _ (outside (mi i).val (mi i).property.1 (mi i).property.2.1 (me i z)))
  have huv : 3*c+4*t ≤ n := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective u u.injective
  exact mixed_packet_of_restrictions H (show (n-(3*c+4*t))+(3*c+4*t)=n by omega)
    hw u p hact hc ha hF r hr hfix

end Erdos1162.NativePacketRecognition

/-- info: 'Erdos1162.NativePacketRecognition.fits_or_hasMixedPacketOrbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.NativePacketRecognition.fits_or_hasMixedPacketOrbits
