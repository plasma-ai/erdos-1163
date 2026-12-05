module

public import Erdos1162.PacketKernels
public import Erdos1162.PGroupSubgroupCount
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Goursat
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic

/-!
# Subgroups of mixed ternary packets and their splitting

For `MixedTernaryPacket c t = (C₃)^c × (A₄)^t`, `card_mixed_ternary_packet_le` bounds the subgroups
with every alternating coordinate surjective by `mixedPacketBound c t`. For an exterior `J` with
`BinaryTripleExterior J`, `mixed_packet_splits` shows that a subgroup of
`J × MixedTernaryPacket c t` projecting onto `J` and onto each alternating coordinate is the product
of `J` with its packet projection, so `card_mixed_packet_extensions_le` gives the same bound.
-/

@[expose] public section

open Equiv MulAction

namespace Erdos1162

/-- The action on fixed cyclic triples and alternating quadruples. -/
abbrev MixedTernaryPacket (c t : ℕ) :=
  (Fin c → Multiplicative (ZMod 3)) × (Fin t → alternatingGroup (Fin 4))

private abbrev V := alternatingGroup.kleinFour (Fin 4)
private abbrev A := alternatingGroup (Fin 4)
private instance : V.Normal := alternatingGroup.normal_kleinFour (by simp)
private theorem cardV : Nat.card V = 4 := alternatingGroup.kleinFour_card_of_card_eq_four (by simp)
private theorem cardA : Nat.card A = 12 := alternatingGroup.card_of_card_eq_four (by simp)
private theorem cardTop : Nat.card (A ⧸ V) = 3 := by
  have h : Nat.card A = Nat.card (A ⧸ V) * Nat.card V := V.card_eq_card_quotient_mul_card_subgroup
  rw [cardV,cardA] at h
  omega

/-- A Sylow subgroup reaches the whole image in a prime-power quotient. -/
private theorem sylow_hits {G T : Type*} [Group G] [Finite G] [Group T] {p : ℕ} [Fact p.Prime]
    (Q : Sylow p G) (f : G →* T) (ht : IsPGroup p T) (g : G) :
    ∃ q : Q, f q.val = f g := by
  let S := Q.mapSurjective f.rangeRestrict_surjective
  have htop : (S : Subgroup f.range) = ⊤ := (S.is_maximal' ((ht.to_subgroup f.range).to_subgroup ⊤) le_top).symm
  have hm : f.rangeRestrict g ∈ (Q : Subgroup G).map f.rangeRestrict := by
    change f.rangeRestrict g ∈ (S : Subgroup f.range)
    rw [htop]
    exact Subgroup.mem_top _
  obtain ⟨q,hq,he⟩ := hm
  exact ⟨⟨q,hq⟩,congrArg Subtype.val he⟩

private theorem sylow_rotates_klein (P : Sylow 3 A) (x y : V) (hx : x ≠ 1) (hy : y ≠ 1) :
    ∃ q : P, (MulAut.conjNormal (H := V) q.val) x = y := by
  classical
  let f := (MulAut.conjNormal (H := V)).comp (P : Subgroup A).subtype
  let : MulAction P V := MulAction.compHom V f
  let O := orbit P x
  have hs : O ⊆ ({1}ᶜ : Set V) := by
    rintro _ ⟨q,rfl⟩ h
    exact hx ((f q).injective (show f q x = f q 1 from h.trans (map_one _).symm))
  have hsize : ({1}ᶜ : Set V).ncard = 3 := by rw [Set.ncard_compl, Set.ncard_singleton,cardV]
  obtain ⟨k,hk⟩ := P.isPGroup'.card_orbit x
  have hne : k ≠ 0 := by
    rintro rfl
    have hfix : x ∈ fixedPoints P V := mem_fixedPoints_iff_card_orbit_eq_one.mpr (by
      rw [← Nat.card_eq_fintype_card, hk,pow_zero])
    have hc : x.val ∈ Subgroup.center A := by
      apply Subgroup.mem_center_iff.mpr
      intro g
      obtain ⟨q,hq⟩ := sylow_hits P (QuotientGroup.mk' V) (IsPGroup.of_card (n := 1) (by simpa using cardTop)) g
      have hm : q.val⁻¹ * g ∈ V := (QuotientGroup.eq_one_iff _).mp (by
        change QuotientGroup.mk' V (q.val⁻¹ * g) = 1
        rw [map_mul,map_inv,hq,inv_mul_cancel])
      let v : V := ⟨_,hm⟩
      let : IsKleinFour V := alternatingGroup.kleinFour_isKleinFour (by simp)
      have hcomm : v.val*x.val = x.val*v.val :=
        congrArg Subtype.val (isMulCommutative_iff.mp IsKleinFour.isMulCommutative v x)
      have hqfix : q.val*x.val*q.val⁻¹ = x.val := congrArg Subtype.val (hfix q)
      have hqx : q.val*x.val = x.val*q.val := by simpa [mul_assoc] using congrArg (· * q.val) hqfix
      have hg : g = q.val * v.val := by change _ = _ * (_⁻¹ * _); group
      calc
        g*x.val = q.val*(v.val*x.val) := by conv_lhs => rw [hg]; rw [mul_assoc]
        _ = x.val*(q.val*v.val) := by rw [hcomm,← mul_assoc,hqx,mul_assoc]
        _ = x.val*g := by rw [← hg]
    rw [alternatingGroup.center_eq_bot (by simp)] at hc
    exact hx (Subtype.ext (Subgroup.mem_bot.mp hc))
  have hge : 3 ≤ O.ncard := by
    change 3 ≤ Nat.card (orbit P x)
    rw [hk]
    exact (show 3^1 ≤ 3^k from Nat.pow_le_pow_right (by decide) (Nat.one_le_iff_ne_zero.mpr hne))
  have he : O = {1}ᶜ := Set.eq_of_subset_of_ncard_le hs (hsize ▸ hge)
  exact (show y ∈ O from he ▸ hy)

private def packetBinary (c t : ℕ) : (Fin t → V) →* MixedTernaryPacket c t where
  toFun x := (1,fun i => (x i).val)
  map_one' := rfl
  map_mul' _ _ := rfl

private def packetTop (c t : ℕ) : MixedTernaryPacket c t →*
    ((Fin c → Multiplicative (ZMod 3)) × (Fin t → A ⧸ V)) where
  toFun x := (x.1,fun i => QuotientGroup.mk' V (x.2 i))
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem packet_ker {c t : ℕ} (g : MixedTernaryPacket c t) (hg : packetTop c t g = 1) :
    ∃ v, packetBinary c t v = g := by
  have h (i : Fin t) : g.2 i ∈ V := (QuotientGroup.eq_one_iff _).mp (congrFun (congrArg Prod.snd hg) i)
  exact ⟨fun i => ⟨_,h i⟩, Prod.ext (congrArg Prod.fst hg).symm rfl⟩

private def packetAction {c t : ℕ} (Q : Subgroup (MixedTernaryPacket c t)) (q : Q) (i : Fin t) : MulAut V :=
  MulAut.conjNormal (q.val.2 i)

private theorem packet_data {c t : ℕ} (H : Subgroup (MixedTernaryPacket c t))
    (hH : ∀ i : Fin t, Function.Surjective (fun h : H => h.val.2 i)) :
    ∃ Q : Subgroup (MixedTernaryPacket c t), IsPGroup 3 Q ∧
      (∀ i (x y : V), x ≠ 1 → y ≠ 1 → ∃ q, packetAction Q q i x = y) ∧
      PacketInvariant (packetAction Q) (H.comap (packetBinary c t)) ∧
      H = (H.comap (packetBinary c t)).map (packetBinary c t) ⊔ Q := by
  classical
  let P : Sylow 3 H := Classical.choice inferInstance
  let Q := (P : Subgroup H).map H.subtype
  have hQ : Q ≤ H := by rintro _ ⟨x,_,rfl⟩; exact x.property
  refine ⟨Q,P.isPGroup'.map H.subtype,?_,?_,le_antisymm ?_ (sup_le (Subgroup.map_comap_le _ _) hQ)⟩
  · intro i x y hx hy
    let e : H →* A := { toFun := fun h => h.val.2 i, map_one' := rfl, map_mul' := fun _ _ => rfl }
    let S := P.mapSurjective (f := e) (hH i)
    obtain ⟨q,hq⟩ := sylow_rotates_klein S x y hx hy
    obtain ⟨p,hp,he⟩ := q.property
    refine ⟨⟨p.val,⟨p,hp,rfl⟩⟩,?_⟩
    change MulAut.conjNormal (H := V) (e p) x = y
    rwa [he]
  · intro q v hv
    have he : packetBinary c t (fun i => packetAction Q q i (v i)) =
        q.val * packetBinary c t v * q.val⁻¹ := by
      apply Prod.ext
      · change 1 = q.val.1 * 1 * q.val.1⁻¹
        simp
      · rfl
    change packetBinary c t _ ∈ H
    rw [he]
    exact H.mul_mem (H.mul_mem (hQ q.property) hv) (H.inv_mem (hQ q.property))
  · intro g hg
    have hcard : Nat.card ((Fin c → Multiplicative (ZMod 3)) × (Fin t → A ⧸ V)) = 3^(c+t) := by
      rw [Nat.card_prod,Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin,cardTop,pow_add]
      change Nat.card (ZMod 3)^c * 3^t = _
      simp
    obtain ⟨q,hq⟩ := sylow_hits P ((packetTop c t).comp H.subtype) (IsPGroup.of_card hcard) ⟨g,hg⟩
    change packetTop c t q.val.val = packetTop c t g at hq
    obtain ⟨v,hv⟩ := packet_ker (g*q.val.val⁻¹) (by simp [hq])
    have hvm : v ∈ H.comap (packetBinary c t) := by
      change packetBinary c t v ∈ H
      rw [hv]
      exact H.mul_mem hg (H.inv_mem q.val.property)
    have hm := Subgroup.mul_mem_sup (Subgroup.mem_map_of_mem (packetBinary c t) hvm)
      (show q.val.val ∈ Q from ⟨q.val,q.property,rfl⟩)
    simpa [hv] using hm

/-- Finite count from a ternary Sylow subgroup and its invariant binary kernel. -/
def mixedPacketBound (c t : ℕ) : ℕ :=
  (3^c * 12^t) * ((c+t+1) * 3^((c+t+1)^2/4)) * (2^t * 4^(t^2/4))

/-- Count literal subgroups on fixed packet coordinates. Every alternating
coordinate has full image. The cyclic coordinates may have arbitrary image. -/
theorem card_mixed_ternary_packet_le (c t : ℕ) :
    Nat.card {H : Subgroup (MixedTernaryPacket c t) //
      ∀ i : Fin t, Function.Surjective (fun h : H => h.val.2 i)} ≤
      mixedPacketBound c t := by
  classical
  unfold mixedPacketBound
  let G := MixedTernaryPacket c t
  let X := {H : Subgroup G // ∀ i : Fin t, Function.Surjective (fun h : H => h.val.2 i)}
  let T := {Q : Subgroup G // IsPGroup 3 Q}
  let Kernels (Q : T) := {W : Subgroup (Fin t → V) // PacketInvariant (packetAction Q.val) W ∧
    ∀ i (x y : V), x ≠ 1 → y ≠ 1 → ∃ q, packetAction Q.val q i x = y}
  let enc (H : X) : Σ Q : T, Kernels Q :=
    let h := packet_data H.val H.property
    ⟨⟨h.choose,h.choose_spec.1⟩,H.val.comap (packetBinary c t),h.choose_spec.2.2.1,h.choose_spec.2.1⟩
  let recover (z : Σ Q : T, Kernels Q) := z.2.val.map (packetBinary c t) ⊔ z.1.val
  have left (H : X) : H.val = recover (enc H) := (packet_data H.val H.property).choose_spec.2.2.2
  have hi : Function.Injective enc := fun H U e => Subtype.ext ((left H).trans ((congrArg recover e).trans (left U).symm))
  have hK (Q : T) : Nat.card (Kernels Q) ≤ 2^t * 4^(t^2/4) := by
    by_cases h : Nonempty (Kernels Q)
    · let F (W : Kernels Q) : {W : Subgroup (Fin t → V) // PacketInvariant (packetAction Q.val) W} :=
        ⟨W.val,W.property.1⟩
      have hinj : Function.Injective F := fun _ _ e => Subtype.ext (congrArg (fun z : {W // PacketInvariant (packetAction Q.val) W} => z.val) e)
      have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by rw [cardV]; decide)
      apply (Nat.card_le_card_of_injective F hinj).trans
      simpa only [cardV] using card_packet_invariant_le (packetAction Q.val) h.some.property.2
    · have : IsEmpty (Kernels Q) := not_nonempty_iff.mp h
      simp
  have hsize : Nat.card G = 3^c * 12^t := by
    rw [show Nat.card G = _ from Nat.card_prod _ _, Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin,cardA]
    change Nat.card (ZMod 3)^c * 12^t = _
    simp
  have hthree := primeSubgroupCount_quadratic_le (G := G) 3 (c+t) (fun P => by
    rw [P.card_eq_multiplicity,hsize,Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_pow,Nat.factorization_pow]
    simp [show (12:ℕ).factorization 3 = 1 by
      rw [show (12:ℕ) = 4*3 by decide, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 4), Nat.Prime.factorization_self Nat.prime_three], Nat.Prime.factorization_self Nat.prime_three])
  apply (Nat.card_le_card_of_injective enc hi).trans
  rw [Nat.card_sigma]
  apply (Finset.sum_le_sum (fun Q _ => hK Q)).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  exact Nat.mul_le_mul_right _ (hsize ▸ hthree)


/-- Killing one coordinate by conjugates preserves earlier trivial coordinates.
In an abelian image the same operation raises the element to a prime power. -/
private theorem abelian_image_primary {J F L D : Type*} [Group J] [Group F] [Group L] [CommGroup D]
    {p t : ℕ} (base : J →* F) (localMap : Fin t → J →* L)
    (faith : ∀ x, base x = 1 → (∀ i, localMap i x = 1) → x = 1)
    (hs : ∀ i, Function.Surjective (localMap i)) (hp : IsPGroup p F)
    (hL : ∀ x : L, ∃ (l : List L) (k : ℕ), l.length = p^k ∧ (l.map (fun q => q*x*q⁻¹)).prod = 1)
    (f : J →* D) (x : J) : ∃ k, (f x)^(p^k) = 1 := by
  classical
  have step (S : Finset (Fin t)) : ∃ (y : J) (k : ℕ), (∀ i ∈ S, localMap i y = 1) ∧ f y = (f x)^(p^k) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨x,0,by simp,by simp⟩
    | insert i S _ ih =>
      obtain ⟨y,k,hy,hf⟩ := ih
      obtain ⟨l,m,hlen,hl⟩ := hL (localMap i y)
      let lift (q : L) := (hs i q).choose
      have hh (q : L) : localMap i (lift q) = q := (hs i q).choose_spec
      let z := (l.map (fun q => lift q*y*(lift q)⁻¹)).prod
      refine ⟨z,k+m,?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa [z,map_list_prod,List.map_map,Function.comp_def,hh] using hl
        · simp [z,map_list_prod,List.map_map,Function.comp_def,hy j hj]
      · simp [z,map_list_prod,List.map_map,Function.comp_def,mul_comm, mul_left_comm, mul_assoc, hf,hlen,pow_add,pow_mul]
  obtain ⟨y,k,hy,hf⟩ := step Finset.univ
  obtain ⟨m,hm⟩ := hp (base y)
  have he : y^(p^m) = 1 := faith _ (by rwa [map_pow]) (fun i => by rw [map_pow,hy i (Finset.mem_univ _),one_pow])
  exact ⟨k+m,by rw [pow_add,pow_mul,← hf,← map_pow,he,map_one]⟩

private theorem alternating_conjugate_product (x : A) :
    ∃ (l : List A) (k : ℕ), l.length = 3^k ∧ (l.map (fun q => q*x*q⁻¹)).prod = 1 := by
  classical
  have hcube : x^3 ∈ V := (QuotientGroup.eq_one_iff _).mp (by
    change QuotientGroup.mk' V (x^3) = 1
    rw [map_pow,← cardTop]
    exact pow_card_eq_one')
  let v : V := ⟨x^3,hcube⟩
  by_cases hv : v = 1
  · refine ⟨[1,1,1],1,rfl,?_⟩
    simpa [v,pow_succ,mul_assoc] using congrArg Subtype.val hv
  let T : Finset V := {1,v}
  have hlt : T.card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ,← Nat.card_eq_fintype_card,cardV]
    exact (Finset.card_insert_le ..).trans_lt (by simp)
  obtain ⟨y,_,hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hy1 : y ≠ 1 := fun h => hy (h ▸ Finset.mem_insert_self _ _)
  have hyv : y ≠ v := fun h => hy (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let z := (v*y)⁻¹
  have hz : z ≠ 1 := by
    intro he
    have hvy : v*y = 1 := inv_eq_one.mp he
    exact hyv ((eq_inv_of_mul_eq_one_right hvy).trans (inv_eq_self_of_exponent_two
      (alternatingGroup.exponent_kleinFour_of_card_eq_four (by simp)) v))
  let P : Sylow 3 A := Classical.choice inferInstance
  obtain ⟨a,ha⟩ := sylow_rotates_klein P v y hv hy1
  obtain ⟨b,hb⟩ := sylow_rotates_klein P v z hv hz
  have ha' : a.val*x^3*a.val⁻¹ = y.val := congrArg Subtype.val ha
  have hb' : b.val*x^3*b.val⁻¹ = z.val := congrArg Subtype.val hb
  refine ⟨[1,1,1,a.val,a.val,a.val,b.val,b.val,b.val],2,rfl,?_⟩
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,one_mul,inv_one,mul_one]
  calc
    _ = x^3 * (a.val*x^3*a.val⁻¹) * (b.val*x^3*b.val⁻¹) := by simp only [pow_succ,pow_zero,one_mul]; group
    _ = 1 := by rw [ha',hb']; exact mul_inv_cancel (v.val*y.val)

private theorem packet_abelian_image {c t : ℕ} (K : Subgroup (MixedTernaryPacket c t))
    (hK : ∀ i : Fin t, Function.Surjective (fun h : K => h.val.2 i))
    {D : Type*} [CommGroup D] (f : K →* D) (x : K) : ∃ k, (f x)^(3^k) = 1 := by
  let base := (MonoidHom.fst ..).comp K.subtype
  let coord (i : Fin t) : K →* A := { toFun h := h.val.2 i, map_one' := rfl, map_mul' _ _ := rfl }
  apply abelian_image_primary base coord _ hK _ alternating_conjugate_product f x
  · intro g hg h
    exact Subtype.ext (Prod.ext hg (funext h))
  · apply IsPGroup.of_card (n := c)
    change Nat.card (Fin c → ZMod 3) = _
    simp

/-- A faithful exterior action on binary orbits and full symmetric triples.
Fixed points do not affect this representation. -/
def BinaryTripleExterior (J : Type*) [Group J] : Prop :=
  ∃ (F : Type) (_ : Group F) (_ : IsPGroup 2 F) (g : ℕ) (e : J →* F × (Fin g → Perm (Fin 3))),
    Function.Injective e ∧ ∀ i, Function.Surjective (fun h => (e h).2 i)

private theorem exterior_abelian_image {J : Type*} [Group J] (hj : BinaryTripleExterior J)
    {D : Type*} [CommGroup D] (f : J →* D) (x : J) : ∃ k, (f x)^(2^k) = 1 := by
  obtain ⟨F,_,hF,g,e,hi,hJ⟩ := hj
  let base := (MonoidHom.fst ..).comp e
  let coord (i : Fin g) : J →* Perm (Fin 3) := ((Pi.evalMonoidHom _ i).comp (MonoidHom.snd ..)).comp e
  apply abelian_image_primary base coord _ hJ hF _ f x
  · intro y hy h
    exact hi ((Prod.ext hy (funext h)).trans e.map_one.symm)
  · intro y
    obtain ⟨q,hq⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr (Perm.cycleType_inv y).symm)
    exact ⟨[1,q],1,rfl,by simp [hq]⟩

private theorem packet_metabelian {c t : ℕ} (K : Subgroup (MixedTernaryPacket c t)) :
    derivedSeries K 2 = ⊥ := by
  let : IsKleinFour V := alternatingGroup.kleinFour_isKleinFour (by simp)
  have hcomm := (isCyclic_of_prime_card (p := 3) cardTop).isMulCommutative
  let : CommGroup (A ⧸ V) := { (inferInstance : Group (A ⧸ V)) with mul_comm := isMulCommutative_iff.mp hcomm }
  have hker := Abelianization.commutator_subset_ker ((packetTop c t).comp K.subtype)
  rw [derivedSeries_succ,derivedSeries_one]
  apply bot_unique (Subgroup.commutator_le.mpr ?_)
  intro x hx y hy
  obtain ⟨v,hv⟩ := packet_ker x.val (hker hx)
  obtain ⟨w,hw⟩ := packet_ker y.val (hker hy)
  apply Subgroup.mem_bot.mpr
  apply commutatorElement_eq_one_iff_mul_comm.mpr
  apply Subtype.ext
  change x.val*y.val = y.val*x.val
  rw [← hv,← hw,← map_mul,← map_mul]
  exact congrArg (packetBinary c t) (funext fun i => isMulCommutative_iff.mp IsKleinFour.isMulCommutative (v i) (w i))

private theorem common_quotient_trivial {J : Type*} [Group J] (hJ : BinaryTripleExterior J)
    {c t : ℕ} (K : Subgroup (MixedTernaryPacket c t))
    (hK : ∀ i : Fin t, Function.Surjective (fun h : K => h.val.2 i))
    (N : Subgroup K) [N.Normal] (f : J →* K ⧸ N) (hf : Function.Surjective f) : N = ⊤ := by
  have trivial (z : K ⧸ N) : Abelianization.of z = 1 := by
    obtain ⟨j,hj⟩ := hf z
    obtain ⟨k,hk⟩ := QuotientGroup.mk'_surjective N z
    obtain ⟨a,ha⟩ := exterior_abelian_image hJ (Abelianization.of.comp f) j
    obtain ⟨b,hb⟩ := packet_abelian_image K hK (Abelianization.of.comp (QuotientGroup.mk' N)) k
    simp only [MonoidHom.comp_apply,hj,hk] at ha hb
    apply orderOf_eq_one_iff.mp
    exact Nat.eq_one_of_dvd_coprimes ((by decide : Nat.Coprime 2 3).pow a b)
      (orderOf_dvd_of_pow_eq_one ha) (orderOf_dvd_of_pow_eq_one hb)
  have he : commutator (K ⧸ N) = ⊤ := by
    rw [← Abelianization.ker_of]
    exact top_unique (fun z _ => trivial z)
  have hbot := map_derivedSeries_eq (QuotientGroup.mk'_surjective N) 2
  rw [packet_metabelian,Subgroup.map_bot,derivedSeries_succ,derivedSeries_one,he] at hbot
  change (⊥ : Subgroup (K ⧸ N)) = commutator (K ⧸ N) at hbot
  rw [he] at hbot
  exact top_unique (fun k _ => (QuotientGroup.eq_one_iff k).mp
    (Subgroup.mem_bot.mp (hbot.symm ▸ Subgroup.mem_top (QuotientGroup.mk' N k))))

/-- On fixed supports a binary and symmetric-triple exterior splits off from
the cyclic-three and alternating-four packet, including all diagonal packets. -/
theorem mixed_packet_splits {J : Type*} [Group J] (hJ : BinaryTripleExterior J) {c t : ℕ}
    (H : Subgroup (J × MixedTernaryPacket c t))
    (hfirst : Function.Surjective (fun h : H => h.val.1))
    (hloc : ∀ i : Fin t, Function.Surjective (fun h : H => h.val.2.2 i)) :
    H = (⊤ : Subgroup J).prod (H.map (MonoidHom.snd ..)) := by
  let K := H.map (MonoidHom.snd ..)
  let f := (MonoidHom.fst ..).comp H.subtype
  let k := (MonoidHom.snd ..).subgroupMap H
  let I := (f.prod k).range
  have hfst : Function.Surjective (Prod.fst ∘ I.subtype) := by
    intro j
    obtain ⟨h,rfl⟩ := hfirst j
    exact ⟨⟨_,⟨h,rfl⟩⟩,rfl⟩
  have hsnd : Function.Surjective (Prod.snd ∘ I.subtype) := by
    intro u
    obtain ⟨h,rfl⟩ := (MonoidHom.snd ..).subgroupMap_surjective H u
    exact ⟨⟨_,⟨h,rfl⟩⟩,rfl⟩
  have hn := Subgroup.normal_goursatSnd hsnd
  have hm := Subgroup.normal_goursatFst hfst
  obtain ⟨e,_⟩ := Subgroup.goursat_surjective hfst hsnd
  have hK (i : Fin t) : Function.Surjective (fun h : K => h.val.2 i) := by
    intro x
    obtain ⟨h,hx⟩ := hloc i x
    exact ⟨k h,hx⟩
  have hall := common_quotient_trivial hJ K hK I.goursatSnd
    (e.toMonoidHom.comp (QuotientGroup.mk' I.goursatFst)) (e.surjective.comp (QuotientGroup.mk'_surjective _))
  have hide (v : K) : ((1 : J),v.val) ∈ H := by
    have hv : v ∈ I.goursatSnd := hall ▸ Subgroup.mem_top v
    obtain ⟨h,he⟩ := Subgroup.mem_goursatSnd.mp hv
    have heq : h.val = (1,v.val) := Prod.ext (congrArg (fun z : J × K => z.1) he) (congrArg (fun z : J × K => z.2.val) he)
    exact heq ▸ h.property
  apply le_antisymm (fun x hx => ⟨Subgroup.mem_top _,Subgroup.mem_map_of_mem _ hx⟩)
  rintro ⟨j,v⟩ ⟨_,hv⟩
  obtain ⟨h,hh⟩ := hfirst j
  have hmem : h.val.2 ∈ K := Subgroup.mem_map_of_mem (MonoidHom.snd ..) h.property
  have hmul := H.mul_mem h.property (hide ⟨_,K.mul_mem (K.inv_mem hmem) hv⟩)
  have he : h.val * (1,h.val.2⁻¹*v) = (j,v) := Prod.ext (by simpa using hh) (by simp)
  exact he ▸ hmul

/-- Bound all actual extensions of one fixed permitted exterior on a fixed
packet layout, with every alternating projection surjective. -/
theorem card_mixed_packet_extensions_le {J : Type*} [Group J] [Finite J]
    (hJ : BinaryTripleExterior J) (c t : ℕ) :
    Nat.card {H : Subgroup (J × MixedTernaryPacket c t) //
      Function.Surjective (fun h : H => h.val.1) ∧ ∀ i : Fin t, Function.Surjective (fun h : H => h.val.2.2 i)} ≤
      mixedPacketBound c t := by
  let X := {H : Subgroup (J × MixedTernaryPacket c t) //
    Function.Surjective (fun h : H => h.val.1) ∧ ∀ i : Fin t, Function.Surjective (fun h : H => h.val.2.2 i)}
  let Y := {K : Subgroup (MixedTernaryPacket c t) // ∀ i : Fin t, Function.Surjective (fun h : K => h.val.2 i)}
  let proj (H : X) : Y := ⟨H.val.map (MonoidHom.snd ..),fun i v => by
    obtain ⟨h,he⟩ := H.property.2 i v
    exact ⟨(MonoidHom.snd ..).subgroupMap H.val h,he⟩⟩
  have hi : Function.Injective proj := by
    intro H U he
    apply Subtype.ext
    rw [mixed_packet_splits hJ H.val H.property.1 H.property.2,
      mixed_packet_splits hJ U.val U.property.1 U.property.2]
    exact congrArg (fun z : Y => (⊤ : Subgroup J).prod z.val) he
  exact (Nat.card_le_card_of_injective proj hi).trans (card_mixed_ternary_packet_le c t)

end Erdos1162
