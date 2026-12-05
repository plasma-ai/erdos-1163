module

public import Erdos1162.CyclicFourPacketSupports
public import Erdos1162.MixedEvenCriticalKernelChart
public import Erdos1162.EvenCriticalOrbitCover

/-!
# Charts for mixed cyclic-four and even critical profiles

`criticalCyclicFourChartHom` places the critical profile product and one packet of `a` cyclic
four-point blocks on `2r + 4a` labels. `HasRealizedMixedEvenCriticalProfile r a H` requires a
subgroup projecting onto each local group whose image under such a placement is `H`. If `H` acts by
translations on each marked block, realizes every translation on each block, and covers every
remaining point by one of the four even critical orbit actions,
`exists_criticalCyclicFourProfileChart` gives this realization on the original labels.
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace Erdos1162

/-- The normalized critical action is on the complement of the marked cyclic-four labels. -/
noncomputable def criticalCyclicFourChartHom {r a : ℕ}
    (u : Fin (4*a) ↪ Fin (2*r+4*a))
    (p : ↥(profileFiber r false)) (l : ProfileLayout false p.val) :
    ProfileActionProduct p × CyclicFourPower a →* Perm (Fin (2*r+4*a)) :=
  (placeCyclicFourPacket u).comp
    ((profileProductChartHom p (profilePointLabel p l)).prodMap (MonoidHom.id _))

/-- The subgroup is realized by one labelled cyclic-four packet and a normalized
critical profile on its complement, with every local action present. -/
def HasRealizedMixedEvenCriticalProfile (r a : ℕ)
    (H : Subgroup (Perm (Fin (2*r+4*a)))) : Prop :=
  ∃ (u : Fin (4*a) ↪ Fin (2*r+4*a)) (p : ↥(profileFiber r false))
    (l : ProfileLayout false p.val) (J : Subgroup (ProfileActionProduct p × CyclicFourPower a)),
    HasFullMixedEvenCriticalProjections p a J ∧
      J.map (criticalCyclicFourChartHom u p l) = H

private theorem exists_exterior_preimage {b v : ℕ}
    (u : Fin v ↪ Fin (b+v)) {x : Fin (b+v)} (hx : x ∉ Set.range u) :
    ∃ j : Fin b, supportChart u (.inr j) = x := by
  obtain ⟨j,rfl⟩ := (supportChart u).surjective x
  cases j with
  | inl i => exact False.elim (hx ⟨i,(supportChart_inl u i).symm⟩)
  | inr i => exact ⟨i,rfl⟩

private theorem placeCyclicFourPacket_apply_outside {b a : ℕ}
    (u : Fin (4*a) ↪ Fin (b+4*a)) (g : Perm (Fin b) × MulZMod4Pow a) (j : Fin b) :
    placeCyclicFourPacket u g (supportChart u (.inr j)) = supportChart u (.inr (g.1 j)) :=
  supportAction_apply_exterior u (cyclicFourPacketPerm a).range
    (g.1,(cyclicFourPacketPerm a).rangeRestrict g.2) j

private theorem placeCyclicFourPacket_apply_inside {b a : ℕ}
    (u : Fin (4*a) ↪ Fin (b+4*a)) (g : Perm (Fin b) × MulZMod4Pow a) (i : Fin (4*a)) :
    placeCyclicFourPacket u g (u i) = u (cyclicFourPacketPerm a g.2 i) :=
  supportAction_apply u (cyclicFourPacketPerm a).range
    (g.1,(cyclicFourPacketPerm a).rangeRestrict g.2) i

private theorem mixed_exterior_has_even_critical_cover {r a : ℕ}
    (H : Subgroup (Perm (Fin (2*r+4*a)))) (u : Fin (4*a) ↪ Fin (2*r+4*a))
    (hH : H ≤ (placeCyclicFourPacket u).range)
    (hcover : ∀ x : Fin (2*r+4*a), x ∉ Set.range u →
      ∃ (i : Fin 6) (v : Fin (profileOrbitDegree i) ↪ Fin (2*r+4*a)),
        i.val < 4 ∧ x ∈ Set.range v ∧ InducesLocalAction H v (profileBlock i).group) :
    HasEvenCriticalOrbitCover ((H.comap (placeCyclicFourPacket u)).map
      (MonoidHom.fst (Perm (Fin (2*r))) (MulZMod4Pow a))) := by
  classical
  let f := placeCyclicFourPacket u
  let L := H.comap f
  let K := L.map (MonoidHom.fst (Perm (Fin (2*r))) (MulZMod4Pow a))
  let s := supportChart u
  have hs : Function.Injective s := s.injective
  have stay (g : Perm (Fin (2*r+4*a))) (hg : g ∈ H) :
      Set.MapsTo g (Set.range u) (Set.range u) := by
    obtain ⟨z,rfl⟩ := hH hg
    rintro _ ⟨i,rfl⟩
    exact ⟨_,(placeCyclicFourPacket_apply_inside u z i).symm⟩
  change HasEvenCriticalOrbitCover K
  intro x
  have hx : s (.inr x) ∉ Set.range u := by
    rintro ⟨j,hj⟩
    exact Sum.inl_ne_inr (hs ((supportChart_inl u j).trans hj))
  obtain ⟨i,v,hi,⟨j,hj⟩,hv⟩ := hcover (s (.inr x)) hx
  have hout (k : Fin (profileOrbitDegree i)) : v k ∉ Set.range u := by
    intro hk
    obtain ⟨p,hp⟩ := (profileBlock i).transitive k j
    obtain ⟨g,hg,hgv⟩ := hv.2 p
    apply hx
    rw [← hj,← hp,← hgv k]
    exact stay g hg hk
  choose w hw using fun k => exists_exterior_preimage u (hout k)
  let e : Fin (profileOrbitDegree i) ↪ Fin (2*r) :=
    ⟨w, fun k k' h => v.injective ((hw k).symm.trans ((congrArg (fun y => s (.inr y)) h).trans (hw k')))⟩
  refine ⟨i,e,hi,⟨j,?_⟩,?_⟩
  · exact Sum.inr.inj (hs ((hw j).trans hj))
  constructor
  · rintro k ⟨g,hg,rfl⟩
    obtain ⟨p,hp⟩ := hv.1 (f g) hg
    refine ⟨p,fun t => ?_⟩
    apply Sum.inr.inj
    apply hs
    change s (.inr (g.1 (w t))) = s (.inr (w (p.val t)))
    rw [← placeCyclicFourPacket_apply_outside u g (w t),hw t,hw (p.val t)]
    exact hp t
  · intro p
    obtain ⟨g,hg,hp⟩ := hv.2 p
    obtain ⟨z,hz⟩ := hH hg
    have hzL : z ∈ L := by
      change placeCyclicFourPacket u z ∈ H
      rwa [hz]
    refine ⟨z.1,⟨z,hzL,rfl⟩,fun t => ?_⟩
    apply Sum.inr.inj
    apply hs
    change s (.inr (z.1 (w t))) = s (.inr (w (p.val t)))
    rw [← placeCyclicFourPacket_apply_outside u z (w t),hw t,hw (p.val t),hz]
    exact hp t

/-- The marked regular packet and a critical cover of its complement produce
one exact subgroup of the product on the original physical labels. -/
theorem exists_criticalCyclicFourProfileChart {r a : ℕ}
    (H : Subgroup (Perm (Fin (2*r+4*a)))) (u : Fin a × MulZMod4 ↪ Fin (2*r+4*a))
    (hact : ∀ g ∈ H, ∀ i, ∃ t : MulZMod4, ∀ z, g (u (i,z)) = u (i,t*z))
    (hfull : ∀ i t, ∃ g ∈ H, ∀ z, g (u (i,z)) = u (i,t*z))
    (hcover : ∀ x : Fin (2*r+4*a), x ∉ Set.range u →
      ∃ (i : Fin 6) (v : Fin (profileOrbitDegree i) ↪ Fin (2*r+4*a)),
        i.val < 4 ∧ x ∈ Set.range v ∧ InducesLocalAction H v (profileBlock i).group) :
    HasRealizedMixedEvenCriticalProfile r a H := by
  classical
  let e := cyclicFourPacketLabels a
  let v := e.symm.toEmbedding.trans u
  have hv (i : Fin a) (z : MulZMod4) : v (e (i,z)) = u (i,z) := by
    change u (e.symm (e (i,z))) = u (i,z)
    rw [e.symm_apply_apply]
  let f := placeCyclicFourPacket v
  have hH : H ≤ f.range := by
    intro g hg
    choose t ht using hact g hg
    let c : MulZMod4Pow a := Multiplicative.ofAdd (fun i => (t i).toAdd)
    have hc (k : Fin (4*a)) : g (v k) = v (cyclicFourPacketPerm a c k) := by
      obtain ⟨⟨i,z⟩,rfl⟩ := e.surjective k
      change g (v (e (i,z))) = v (cyclicFourPacketPerm a c (cyclicFourPacketLabels a (i,z)))
      rw [cyclicFourPacketPerm_apply]
      exact (congrArg g (hv i z)).trans ((ht i z).trans (hv i (t i*z)).symm)
    obtain ⟨k,hk⟩ := exists_supportAction v (cyclicFourPacketPerm a).range g
      ((cyclicFourPacketPerm a).rangeRestrict c) hc
    exact ⟨(k,c),hk⟩
  let L := H.comap f
  let K := L.map (MonoidHom.fst (Perm (Fin (2*r))) (MulZMod4Pow a))
  have hcover' : HasEvenCriticalOrbitCover K := by
    apply mixed_exterior_has_even_critical_cover H v hH
    intro x hx
    apply hcover x
    rintro ⟨⟨i,z⟩,rfl⟩
    exact hx ⟨e (i,z),hv i z⟩
  obtain ⟨p,lab,J,hJ,heq⟩ := exists_even_profileProductChart K hcover'.hasOrbitCharts
  obtain ⟨l,P,hP,hPmap⟩ := exists_normalized_profileProductChart p lab J hJ
  rw [heq] at hPmap
  let q := profileProductChartHom p (profilePointLabel p l)
  let f' := q.prodMap (MonoidHom.id (CyclicFourPower a))
  have hPq : P.map q = K := hPmap
  have hxLift (x : L) : ∃ y : P, q y.val = x.val.1 := by
    have hmem : x.val.1 ∈ P.map q := hPq.symm ▸ ⟨x.val,x.property,rfl⟩
    obtain ⟨y,hy,he⟩ := hmem
    exact ⟨⟨y,hy⟩,he⟩
  have hLift : L ≤ f'.range := by
    intro x hx
    obtain ⟨y,hy⟩ := hxLift ⟨x,hx⟩
    exact ⟨(y.val,x.2),Prod.ext hy rfl⟩
  let W := L.comap f'
  refine ⟨v,p,l,W,⟨?_,?_⟩,?_⟩
  · intro i t
    obtain ⟨y,hy⟩ := hP i t
    have hmem : q y.val ∈ K := hPq ▸ ⟨y.val,y.property,rfl⟩
    obtain ⟨x,hx,he⟩ := hmem
    exact ⟨⟨(y.val,x.2),show f' (y.val,x.2) ∈ L from
      (Prod.ext he.symm rfl : f' (y.val,x.2) = x).symm ▸ hx⟩,hy⟩
  · intro i t
    obtain ⟨g,hg,hgact⟩ := hfull i (Multiplicative.ofAdd t)
    obtain ⟨x,hx⟩ := hH hg
    have hxL : x ∈ L := by
      change f x ∈ H
      rwa [hx]
    obtain ⟨y,hy⟩ := hxLift ⟨x,hxL⟩
    refine ⟨⟨(y.val,x.2),show f' (y.val,x.2) ∈ L from
      (Prod.ext hy rfl : f' (y.val,x.2) = x).symm ▸ hxL⟩,?_⟩
    have hxe := placeCyclicFourPacket_apply_inside v x (e (i,1))
    change f x (v (e (i,1))) =
      v (cyclicFourPacketPerm a x.2 (cyclicFourPacketLabels a (i,1))) at hxe
    rw [hx,cyclicFourPacketPerm_apply] at hxe
    change g (v (e (i,1))) = v (e (i,Multiplicative.ofAdd (x.2.toAdd i)*1)) at hxe
    rw [hv,hv,hgact,mul_one,mul_one] at hxe
    exact congrArg Multiplicative.toAdd (congrArg Prod.snd (u.injective hxe)).symm
  · change W.map (f.comp f') = H
    rw [← Subgroup.map_map, Subgroup.map_comap_eq_self hLift,
      Subgroup.map_comap_eq_self hH]

/-- info: 'Erdos1162.exists_criticalCyclicFourProfileChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_criticalCyclicFourProfileChart

end Erdos1162
