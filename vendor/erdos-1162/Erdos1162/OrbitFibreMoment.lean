module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Goursat
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.Data.Fintype.Perm

/-!
# Moments of orbit fibre counts

`orbitQuotientMapEquivFibre` identifies `OrbitQuotientMap J L`, the choices of a normal subgroup
`N ≤ L` and an epimorphism `J → L/N`, with `OrbitFibre J L`, the subgroups of the ambient product
projecting onto `J` and `L`. For `L ≤ S_v`, `orbitFibre_moment_le` bounds the sum of the `q`-th
powers of the fibre counts over `J ≤ S_b` by the subgroup count in degree `b+qv`.
`orbitQuotientMap_tail_le` bounds the corresponding thresholded sum of fibre counts, multiplied by
the threshold to the power `q`, by the subgroup count in degree `b+(q+1)v`.
-/

@[expose] public section

namespace Erdos1162

open Equiv

/-- Literal subgroup extensions over an exterior group with full local action. -/
abbrev OrbitFibre {G : Type*} [Group G] (J : Subgroup G) (L : Type*) [Group L] :=
  {S : Subgroup (G × L) // S.map (MonoidHom.fst G L) = J ∧ S.map (MonoidHom.snd G L) = ⊤}

namespace OrbitFibre

variable {G L : Type*} [Group G] [Group L] {J : Subgroup G} {q : ℕ}

/-- Impose every chosen fibre on its own copy of the local group with one shared exterior. -/
private def simultaneous (S : Fin q → OrbitFibre J L) : Subgroup (G × (Fin q → L)) where
  carrier := {p | p.1 ∈ J ∧ ∀ i, (p.1, p.2 i) ∈ (S i).val}
  one_mem' := ⟨J.one_mem, fun i => (S i).val.one_mem⟩
  mul_mem' h k := ⟨J.mul_mem h.1 k.1, fun i => (S i).val.mul_mem (h.2 i) (k.2 i)⟩
  inv_mem' h := ⟨J.inv_mem h.1, fun i => (S i).val.inv_mem (h.2 i)⟩

private theorem exists_lift (S : OrbitFibre J L) {g : G} (h : g ∈ J) :
    ∃ l : L, (g,l) ∈ S.val := by
  rw [← S.property.1] at h
  obtain ⟨⟨g,l⟩, h, rfl⟩ := h
  exact ⟨l,h⟩

private theorem map_exterior (S : Fin q → OrbitFibre J L) :
    (simultaneous S).map (MonoidHom.fst ..) = J := by
  ext g
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx.1
  · intro h
    choose l hl using fun i => exists_lift (S i) h
    exact ⟨(g,l), ⟨h,hl⟩, rfl⟩

private theorem recover (S : Fin q → OrbitFibre J L) (i : Fin q) (g : G) (l : L) :
    (g,l) ∈ (S i).val ↔ ∃ t : Fin q → L, (g,t) ∈ simultaneous S ∧ t i = l := by
  constructor
  · intro h
    have hg : g ∈ J := (S i).property.1 ▸
      (show g ∈ (S i).val.map (MonoidHom.fst G L) from ⟨(g,l),h,rfl⟩)
    choose t ht using fun j => exists_lift (S j) hg
    refine ⟨Function.update t i l, ⟨hg, ?_⟩, Function.update_self ..⟩
    intro j
    by_cases he : j = i
    · subst j
      simpa using h
    · simpa [Function.update_of_ne he] using ht j
  · rintro ⟨t, ht, rfl⟩
    exact ht.2 i

private theorem simultaneous_injective :
    Function.Injective (fun x : Σ J : Subgroup G, Fin q → OrbitFibre J L => simultaneous x.2) := by
  rintro ⟨J,S⟩ ⟨J',T⟩ h
  have hJ := congrArg (Subgroup.map (MonoidHom.fst ..)) h
  change (simultaneous S).map _ = (simultaneous T).map _ at hJ
  rw [map_exterior, map_exterior] at hJ
  subst J'
  congr 1
  funext i
  apply Subtype.ext
  ext ⟨g,l⟩
  rw [recover S, recover T]
  exact Eq.to_iff (congrArg (fun K : Subgroup (G × (Fin q → L)) =>
    ∃ t : Fin q → L, (g,t) ∈ K ∧ t i = l) h)

end OrbitFibre

/-- The q-th moment of the number of literal extensions fits inside the subgroup
count on the exterior labels and q disjoint copies of the local orbit. -/
theorem orbitFibre_moment_le (b v q : ℕ) (L : Subgroup (Perm (Fin v))) :
    ∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitFibre J L)) ^ q ≤
      Nat.card (Subgroup (Perm (Fin (b+q*v)))) := by
  classical
  let G := Perm (Fin b)
  let B := Σ _ : Fin q, Fin v
  let localAction : (Fin q → L) →* Perm B :=
    (Perm.sigmaCongrRightHom (fun _ : Fin q => Fin v)).comp
      { toFun := fun x i => (x i).val, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hi : Function.Injective localAction := by
    intro x y h
    have he := Perm.sigmaCongrRightHom_injective h
    exact funext fun i => Subtype.ext (congrFun he i)
  let action : G × (Fin q → L) →* Perm (Fin b ⊕ B) :=
    (Perm.sumCongrHom (Fin b) B).comp ((MonoidHom.id G).prodMap localAction)
  have ha : Function.Injective action :=
    Perm.sumCongrHom_injective.comp (Function.Injective.prodMap (fun _ _ h => h) hi)
  let labels : (Fin b ⊕ B) ≃ Fin (b+q*v) := Fintype.equivFinOfCardEq (by simp [B])
  let encode (x : Σ J : Subgroup G, Fin q → OrbitFibre J L) :=
    labels.permCongrHom.mapSubgroup ((OrbitFibre.simultaneous x.2).map action)
  have he : Function.Injective encode :=
    labels.permCongrHom.mapSubgroup.injective.comp ((Subgroup.map_injective ha).comp
      OrbitFibre.simultaneous_injective)
  simpa only [Nat.card_sigma, Nat.card_fun, Nat.card_fin] using Nat.card_le_card_of_injective encode he

/-- A literal normal subgroup of the local group and an epimorphism onto its quotient. -/
abbrev OrbitQuotientMap (J L : Type*) [Group J] [Group L] :=
  Σ N : {N : Subgroup L // N.Normal}, letI := N.property
    {f : J →* (L ⧸ N.val) // Function.Surjective f}

def quotientFibre {G L : Type*} [Group G] [Group L] {J : Subgroup G}
    (N : Subgroup L) [N.Normal] (f : J →* L ⧸ N) (hf : Function.Surjective f) :
    OrbitFibre J L := by
  let S : Subgroup (G × L) :=
    { carrier := {p | ∃ hg : p.1 ∈ J, f ⟨p.1,hg⟩ = QuotientGroup.mk' N p.2}
      one_mem' := ⟨J.one_mem, by change f 1 = _; simp⟩
      mul_mem' := by
        rintro ⟨g,l⟩ ⟨g',l'⟩ ⟨hg,h⟩ ⟨hg',h'⟩
        refine ⟨J.mul_mem hg hg', ?_⟩
        change f (⟨g,hg⟩ * ⟨g',hg'⟩) = QuotientGroup.mk' N (l*l')
        rw [map_mul, map_mul, h, h']
      inv_mem' := by
        rintro ⟨g,l⟩ ⟨hg,h⟩
        refine ⟨J.inv_mem hg, ?_⟩
        change f (⟨g,hg⟩ : J)⁻¹ = QuotientGroup.mk' N l⁻¹
        rw [map_inv, map_inv, h] }
  refine ⟨S, ?_, ?_⟩
  · ext g
    constructor
    · rintro ⟨⟨g,l⟩,⟨hg,_⟩,rfl⟩
      exact hg
    · intro hg
      obtain ⟨l,hl⟩ := QuotientGroup.mk'_surjective N (f ⟨g,hg⟩)
      exact ⟨(g,l),⟨hg,hl.symm⟩,rfl⟩
  · apply top_unique
    intro l _
    obtain ⟨g,hg⟩ := hf (QuotientGroup.mk' N l)
    exact ⟨(g.val,l),⟨g.property,hg⟩,rfl⟩

theorem mem_quotientFibre {G L : Type*} [Group G] [Group L] {J : Subgroup G}
    (N : Subgroup L) [N.Normal] (f : J →* L ⧸ N) (hf : Function.Surjective f) (g : J) (l : L) :
    (g.val,l) ∈ (quotientFibre N f hf).val ↔ f g = QuotientGroup.mk' N l :=
  ⟨fun ⟨_,h⟩ => h, fun h => ⟨g.property,h⟩⟩

noncomputable def quotientFibreEmbedding {G L : Type*} [Group G] [Group L] (J : Subgroup G) :
    OrbitQuotientMap J L ↪ OrbitFibre J L where
  toFun := fun ⟨N,f⟩ => @quotientFibre G L _ _ J N.val N.property f.val f.property
  inj' := by
    rintro ⟨⟨N,hN⟩,⟨f,hf⟩⟩ ⟨⟨M,hM⟩,⟨g,hg⟩⟩ he
    let _ := hN
    let _ := hM
    change quotientFibre N f hf = quotientFibre M g hg at he
    have hNM : N = M := by
      ext l
      have h := congrArg (fun S : OrbitFibre J L => ((1 : J).val,l) ∈ S.val) he
      simpa only [mem_quotientFibre, map_one, eq_comm (a := (1 : L ⧸ N)),
        eq_comm (a := (1 : L ⧸ M)), QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] using h.to_iff
    subst M
    have hfg : f = g := by
      ext j
      obtain ⟨l,hl⟩ := QuotientGroup.mk'_surjective N (f j)
      have h := (mem_quotientFibre N f hf j l).mpr hl.symm
      rw [he] at h
      exact hl.symm.trans ((mem_quotientFibre N g hg j l).mp h).symm
    subst g
    rfl

/-- Every subgroup over the exterior with full local action comes from exactly
one normal quotient and one epimorphism onto it. -/
noncomputable def orbitQuotientMapEquivFibre {G L : Type*} [Group G] [Group L] (J : Subgroup G) :
    OrbitQuotientMap J L ≃ OrbitFibre J L := by
  apply Equiv.ofBijective (quotientFibreEmbedding J)
  refine ⟨(quotientFibreEmbedding J).injective, ?_⟩
  intro S
  have hs : Function.Surjective (Prod.snd ∘ S.val.subtype) := by
    intro l
    have hl : l ∈ S.val.map (MonoidHom.snd G L) := by rw [S.property.2]; exact Subgroup.mem_top l
    obtain ⟨p,hp,rfl⟩ := hl
    exact ⟨⟨p,hp⟩,rfl⟩
  let N := S.val.goursatSnd
  let _ : N.Normal := Subgroup.normal_goursatSnd hs
  have lifts (j : J) : ∃ l : L, (j.val,l) ∈ S.val := by
    have hj : j.val ∈ S.val.map (MonoidHom.fst G L) := S.property.1.symm ▸ j.property
    obtain ⟨⟨g,l⟩,hg,he⟩ := hj
    change g = j.val at he
    exact ⟨l,he ▸ hg⟩
  choose lift hlift using lifts
  have coset (j : J) (x y : L) (hx : (j.val,x) ∈ S.val) :
      (j.val,y) ∈ S.val ↔ QuotientGroup.mk' N y = QuotientGroup.mk' N x := by
    change _ ↔ (y : L ⧸ N) = x
    rw [QuotientGroup.eq_iff_div_mem, Subgroup.mem_goursatSnd]
    constructor
    · intro hy
      simpa [Prod.div_def] using S.val.div_mem hy hx
    · intro h
      simpa [Prod.mul_def] using S.val.mul_mem h hx
  let f : J →* L ⧸ N :=
    { toFun := fun j => QuotientGroup.mk' N (lift j)
      map_one' := by
        have h := (coset 1 (lift 1) 1 (hlift 1)).mp S.val.one_mem
        simpa using h.symm
      map_mul' := fun j k => by
        rw [← map_mul]
        exact ((coset (j*k) _ _ (hlift (j*k))).mp (S.val.mul_mem (hlift j) (hlift k))).symm }
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨l,rfl⟩ := QuotientGroup.mk'_surjective N z
    obtain ⟨⟨⟨g,l⟩,hp⟩,rfl⟩ := hs l
    have hg : g ∈ J := S.property.1 ▸ (show g ∈ S.val.map (MonoidHom.fst ..) from ⟨(g,l),hp,rfl⟩)
    exact ⟨⟨g,hg⟩, ((coset _ _ _ (hlift ⟨g,hg⟩)).mp hp).symm⟩
  refine ⟨⟨⟨N,inferInstance⟩,⟨f,hf⟩⟩, Subtype.ext ?_⟩
  ext ⟨g,l⟩
  change (∃ hg : g ∈ J, f ⟨g,hg⟩ = QuotientGroup.mk' N l) ↔ _
  constructor
  · rintro ⟨hg,h⟩
    exact (coset _ _ _ (hlift ⟨g,hg⟩)).mpr h.symm
  · intro h
    have hg : g ∈ J := S.property.1 ▸ (show g ∈ S.val.map (MonoidHom.fst ..) from ⟨(g,l),h,rfl⟩)
    exact ⟨hg, ((coset _ _ _ (hlift ⟨g,hg⟩)).mp h).symm⟩

theorem card_orbitQuotientMap_eq_fibre {G L : Type*} [Group G] [Group L] (J : Subgroup G) :
    Nat.card (OrbitQuotientMap J L) = Nat.card (OrbitFibre J L) :=
  Nat.card_congr (orbitQuotientMapEquivFibre J)

theorem orbitQuotientMapEquivFibre_goursatSnd {G L : Type*} [Group G] [Group L]
    {J : Subgroup G} (x : OrbitQuotientMap J L) :
    (orbitQuotientMapEquivFibre J x).val.goursatSnd = x.1.val := by
  obtain ⟨⟨N,hN⟩,⟨f,hf⟩⟩ := x
  let := hN
  change (quotientFibre N f hf).val.goursatSnd = N
  ext l
  rw [Subgroup.mem_goursatSnd]
  change (((1 : J).val,l) ∈ (quotientFibre N f hf).val) ↔ _
  rw [mem_quotientFibre,map_one,eq_comm,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]

/-- In the upper-bound argument, Z(J) counts epimorphisms onto every literal
normal quotient of L. Large values are controlled by the subgroup count at a larger degree. -/
theorem orbitQuotientMap_tail_le (b v q t : ℕ) (L : Subgroup (Perm (Fin v))) :
    t^q * (∑ J : Subgroup (Perm (Fin b)), if t ≤ Nat.card (OrbitQuotientMap J L) then
      Nat.card (OrbitQuotientMap J L) else 0) ≤ Nat.card (Subgroup (Perm (Fin (b+(q+1)*v)))) := by
  classical
  rw [Finset.mul_sum]
  apply le_trans _ (orbitFibre_moment_le b v (q+1) L)
  apply Finset.sum_le_sum
  intro J _
  let z := Nat.card (OrbitQuotientMap J L)
  change t^q * (if t ≤ z then z else 0) ≤ _
  split_ifs with ht
  · have hz : z ≤ Nat.card (OrbitFibre J L) :=
      Nat.card_le_card_of_injective (quotientFibreEmbedding (L := L) J) (quotientFibreEmbedding J).injective
    calc
      t^q * z ≤ z^q * z := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht _)
      _ = z^(q+1) := (pow_succ z q).symm
      _ ≤ _ := Nat.pow_le_pow_left hz _
  · simp

end Erdos1162
