module

public import Erdos1162.OrbitKernelComparison
public import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Characters separating invariant kernel subgroups

`SeparatesKernelQuotients π C t` requires each `U`-invariant subgroup of `ker π` to be the common
kernel of the conjugates of some `t` characters into `C`. This bounds the number of invariant
subgroups by `|Hom(ker π,C)|^t` and, for a surjection `π : U → Q` with abelian kernel, bounds
restrictions above a fixed quotient fibre through characters of its exterior kernel. For a minimal
normal kernel, `card_invariants_le_two` gives at most two invariant subgroups and
`separates_of_minimal` obtains separation from one nontrivial character.
-/

@[expose] public section

open Equiv

namespace Erdos1162.OrbitFibre

variable {G K C : Type} [Group G] [Group K] [Group C] {F : Subgroup G}

private abbrev axis (R : {R : Subgroup (G × K) // R.map (MonoidHom.fst ..) = F}) := R.val.comap (MonoidHom.inr G K)

private theorem hasEntry (R : {R : Subgroup (G × K) // R.map (MonoidHom.fst ..) = F}) (x : F) : ∃ k : K, (x.val,k) ∈ R.val := by
  have hx : x.val ∈ R.val.map (MonoidHom.fst ..) := by rw [R.property]; exact x.property
  obtain ⟨⟨_,k⟩,hk,he⟩ := hx
  exact ⟨k,he ▸ hk⟩

private theorem equal_character (R : {R : Subgroup (G × K) // R.map (MonoidHom.fst ..) = F}) (χ : K →* C) (hχ : axis R ≤ χ.ker)
    {x : G} {a b : K} (ha : (x,a) ∈ R.val) (hb : (x,b) ∈ R.val) : χ a = χ b := by
  have h : a*b⁻¹ ∈ axis R := by
    change ((1:G),a*b⁻¹) ∈ R.val
    have hd : (x*x⁻¹,a*b⁻¹) ∈ R.val := R.val.mul_mem ha (R.val.inv_mem hb)
    simpa only [mul_inv_cancel] using hd
  exact mul_inv_eq_one.mp (by simpa only [MonoidHom.mem_ker,map_mul,map_inv] using hχ h)

private noncomputable def character (R : {R : Subgroup (G × K) // R.map (MonoidHom.fst ..) = F}) (χ : K →* C) (hχ : axis R ≤ χ.ker) : F →* C where
  toFun x := χ (hasEntry R x).choose
  map_one' := (equal_character R χ hχ (hasEntry R 1).choose_spec R.val.one_mem).trans χ.map_one
  map_mul' x y := (equal_character R χ hχ (hasEntry R (x*y)).choose_spec
    (R.val.mul_mem (hasEntry R x).choose_spec (hasEntry R y).choose_spec)).trans (χ.map_mul ..)

private theorem character_entry (R : {R : Subgroup (G × K) // R.map (MonoidHom.fst ..) = F}) (χ : K →* C) (hχ : axis R ≤ χ.ker)
    (x : F) (k : K) (h : (x.val,k) ∈ R.val) : character R χ hχ x = χ k :=
  equal_character R χ hχ (hasEntry R x).choose_spec h

variable {U Q : Type} [Group U] [Group Q] (π : U →* Q)

/-- The possible intersections with the local kernel are invariant under the entire local group. -/
abbrev InvariantKernelSubgroups :=
  {I : Subgroup π.ker // ∀ (u : U) (a : π.ker), a ∈ I → MulAut.conjNormal u a ∈ I}

private theorem conjugate_eq [IsMulCommutative π.ker] {u v : U} (he : π u = π v) (k : π.ker) :
    MulAut.conjNormal u k = MulAut.conjNormal v k := by
  let a : π.ker := ⟨v⁻¹*u,by change π _ = 1; simp [he]⟩
  have ha : v*a.val = u := by simp [a]
  have hcomm : a.val*k.val = k.val*a.val := congrArg Subtype.val (IsMulCommutative.is_comm.comm a k)
  apply Subtype.ext
  simp only [MulAut.conjNormal_apply,← ha,mul_inv_rev]
  calc
    _ = v*(a.val*k.val)*a.val⁻¹*v⁻¹ := by group
    _ = v*k.val*v⁻¹ := by rw [hcomm]; group

private theorem conjugate_entry [IsMulCommutative π.ker] {J : Subgroup G}
    {T : OrbitFibre J Q} (S : FibreAbove π T)
    {g x : G} {u : U} (hg : (g,π u) ∈ T.val) {k : π.ker}
    (hx : (x,k) ∈ (kernelRestriction π S).val) :
    (g*x*g⁻¹,MulAut.conjNormal u k) ∈ (kernelRestriction π S).val := by
  rw [← S.property] at hg
  obtain ⟨⟨y,v⟩,hy,hyv⟩ := hg
  have h₁ : y = g := congrArg Prod.fst hyv
  have h₂ : π v = π u := congrArg Prod.snd hyv
  subst y
  rw [← conjugate_eq π h₂ k]
  exact S.val.mul_mem (S.val.mul_mem hy hx) (S.val.inv_mem hy)

private theorem axis_invariant [IsMulCommutative π.ker] {J : Subgroup G}
    {T : OrbitFibre J Q} (S : FibreAbove π T)
    (u : U) (k : π.ker) (hk : k ∈ axis (kernelRestriction π S)) :
    MulAut.conjNormal u k ∈ axis (kernelRestriction π S) := by
  have hu : π u ∈ T.val.map (MonoidHom.snd ..) := by rw [T.property.2]; exact Subgroup.mem_top _
  obtain ⟨⟨g,q⟩,h,hq⟩ := hu
  change q = π u at hq
  subst q
  have hc := conjugate_entry π S (u := u) h hk
  change ((1:G),MulAut.conjNormal u k) ∈ (kernelRestriction π S).val
  simpa only [mul_one,mul_inv_cancel] using hc

/-- Characters of a kernel quotient distinguish its elements if their conjugates
have common kernel equal to the specified subgroup. -/
def SeparatesKernelQuotients (C : Type) [Group C] (t : ℕ) : Prop :=
  ∀ I : InvariantKernelSubgroups π, ∃ χ : Fin t → (π.ker →* C),
    (∀ j, I.val ≤ (χ j).ker) ∧
    ∀ k : π.ker, (∀ (u : U) (j : Fin t), χ j (MulAut.conjNormal u k) = 1) → k ∈ I.val

/-- An invariant intersection is determined by the common kernel of all
conjugates of its test characters. -/
theorem card_invariants_le_characters [Finite U] [Finite C] (t : ℕ)
    (hsep : SeparatesKernelQuotients π C t) :
    Nat.card (InvariantKernelSubgroups π) ≤ Nat.card (π.ker →* C)^t := by
  choose χ hkill hsep using hsep
  have hi : Function.Injective χ := by
    intro I J he
    have incl (I J : InvariantKernelSubgroups π) (he : χ I = χ J) : I.val ≤ J.val := by
      intro k hk
      apply hsep
      intro u j
      rw [← he]
      exact hkill I j (I.property u k hk)
    exact Subtype.ext (le_antisymm (incl I J he) (incl J I he.symm))
  let : Finite (π.ker →* C) := Finite.of_injective
    (fun f : π.ker →* C => (f : π.ker → C)) DFunLike.coe_injective
  simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_injective χ hi

/-- A minimal normal kernel has at most two invariant subgroups. -/
theorem card_invariants_le_two (hmin : ∀ I : InvariantKernelSubgroups π, I.val = ⊥ ∨ I.val = ⊤) :
    Nat.card (InvariantKernelSubgroups π) ≤ 2 := by
  classical
  let f (I : InvariantKernelSubgroups π) : Bool := decide (I.val = ⊤)
  have hi : Function.Injective f := by
    intro I J h
    by_cases ht : I.val = ⊤
    · have hJ : J.val = ⊤ := of_decide_eq_true (h.symm.trans (decide_eq_true ht))
      exact Subtype.ext (ht.trans hJ.symm)
    · have hJ : J.val ≠ ⊤ := fun hJ => ht (of_decide_eq_true (h.trans (decide_eq_true hJ)))
      exact Subtype.ext (((hmin I).resolve_right ht).trans ((hmin J).resolve_right hJ).symm)
  simpa using Nat.card_le_card_of_injective f hi

/-- For a minimal normal kernel, the conjugates of any nontrivial character
already distinguish all elements. -/
theorem separates_of_minimal (hmin : ∀ I : InvariantKernelSubgroups π, I.val = ⊥ ∨ I.val = ⊤)
    (χ : π.ker →* C) (hχ : χ ≠ 1) : SeparatesKernelQuotients π C 1 := by
  let K : Subgroup π.ker :=
    { carrier := {k | ∀ u : U, χ (MulAut.conjNormal u k) = 1}
      one_mem' := fun u => by simp
      mul_mem' := fun ha hb u => by simp only [map_mul,ha u,hb u,mul_one]
      inv_mem' := fun ha u => by simp only [map_inv,ha u,inv_one] }
  have inv (u : U) (k : π.ker) (hk : k ∈ K) : MulAut.conjNormal u k ∈ K := by
    intro v
    simpa only [map_mul,MulAut.mul_apply] using hk (v*u)
  have proper : K ≠ ⊤ := by
    intro he
    apply hχ
    ext k
    have hk : k ∈ K := he ▸ Subgroup.mem_top k
    simpa using hk 1
  have hK : K = ⊥ := (hmin ⟨K,inv⟩).resolve_right proper
  intro I
  rcases hmin I with hI | hI
  · refine ⟨fun _ => χ, fun _ => hI ▸ bot_le, fun k h => ?_⟩
    rw [hI,← hK]
    exact fun u => h u 0
  · exact ⟨fun _ => 1, fun _ _ _ => rfl, fun k _ => hI ▸ Subgroup.mem_top k⟩

/-- Above one quotient subgroup, the tested exterior characters recover the
entire kernel fibre. Conjugation is independent of the chosen quotient lift
because the kernel is abelian. -/
theorem card_partial_restrictions_le_characters [Finite G] [Finite U] [Finite Q] [Finite C]
    [IsMulCommutative π.ker] {J : Subgroup G} (T : OrbitFibre J Q)
    (t : ℕ) (hχ : SeparatesKernelQuotients π C t) :
    Nat.card (Set.range (kernelRestriction (T := T) π)) ≤ Nat.card (InvariantKernelSubgroups π) *
        Nat.card (T.exteriorKernel →* C)^t := by
  classical
  let r := kernelRestriction (T := T) π
  let I (R : Set.range r) : InvariantKernelSubgroups π := ⟨axis R.val,by
    obtain ⟨S,hS⟩ := R.property
    rw [← hS]
    exact axis_invariant π S⟩
  choose χ hkill hsep using hχ
  let enc (R : Set.range r) := (I R, fun j => character R.val (χ (I R) j) (hkill (I R) j))
  have hi : Function.Injective enc := by
    intro R S h
    have hI : I R = I S := congrArg Prod.fst h
    have htest := congrArg Prod.snd h
    have incl (R S : Set.range r) (hI : I R = I S)
        (htest : (enc R).2 = (enc S).2) : R.val.val ≤ S.val.val := by
      intro ⟨x,k⟩ hk
      obtain ⟨r',hr⟩ := R.property
      obtain ⟨s',hs⟩ := S.property
      have hx : x ∈ T.exteriorKernel := R.val.property ▸ ⟨(x,k),hk,rfl⟩
      obtain ⟨l,hl⟩ := hasEntry S.val ⟨x,hx⟩
      have hd : k*l⁻¹ ∈ (I S).val := by
        apply hsep
        intro u j
        have hu : π u ∈ T.val.map (MonoidHom.snd ..) := by rw [T.property.2]; exact Subgroup.mem_top _
        obtain ⟨⟨g,v⟩,hg,hev⟩ := hu
        change v = π u at hev
        subst v
        have hr' : (g*x*g⁻¹,MulAut.conjNormal u k) ∈ R.val.val := by
          rw [← hr] at hk ⊢
          exact conjugate_entry π r' hg hk
        have hs' : (g*x*g⁻¹,MulAut.conjNormal u l) ∈ S.val.val := by
          rw [← hs] at hl ⊢
          exact conjugate_entry π s' hg hl
        let y : T.exteriorKernel := ⟨g*x*g⁻¹,R.val.property ▸ ⟨_,hr',rfl⟩⟩
        have hR := character_entry R.val _ (hkill (I R) j) y _ hr'
        have hS := character_entry S.val _ (hkill (I S) j) y _ hs'
        have hj := congrArg (fun f : Fin t → (T.exteriorKernel →* C) => f j y) htest
        change character R.val _ (hkill (I R) j) y = character S.val _ (hkill (I S) j) y at hj
        have same := hR.symm.trans (hj.trans hS)
        rw [hI] at same
        simp only [map_mul,map_inv,same,mul_inv_cancel]
      have hd' : ((1:G),k*l⁻¹) ∈ S.val.val := hd
      have hm : ((1:G)*x,k*l⁻¹*l) ∈ S.val.val := S.val.val.mul_mem hd' hl
      simpa only [one_mul,inv_mul_cancel_right] using hm
    exact Subtype.ext (Subtype.ext (le_antisymm (incl R S hI htest) (incl S R hI.symm htest.symm)))
  let : Finite (T.exteriorKernel →* C) := Finite.of_injective
    (fun f : T.exteriorKernel →* C => (f : T.exteriorKernel → C)) DFunLike.coe_injective
  simpa only [Nat.card_prod,Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_injective enc hi

/-- Above one quotient subgroup, the tested exterior characters recover the
entire kernel fibre. Conjugation is independent of the chosen quotient lift
because the kernel is abelian. -/
theorem card_restrictions_le_characters [Finite G] [Finite U] [Finite Q] [Finite C]
    [IsMulCommutative π.ker] {J : Subgroup G} (hπ : Function.Surjective π) (T : OrbitFibre J Q)
    (t : ℕ) (hχ : SeparatesKernelQuotients π C t) :
    Nat.card (Set.range (fun x : {S : OrbitFibre J U // quotientImage π hπ S = T} =>
      restrictKernel π x.val x.property)) ≤ Nat.card (InvariantKernelSubgroups π) *
        Nat.card (T.exteriorKernel →* C)^t := by
  let f (R : Set.range (fun x : {S : OrbitFibre J U // quotientImage π hπ S = T} =>
      restrictKernel π x.val x.property)) : Set.range (kernelRestriction (T := T) π) :=
    ⟨⟨R.val.val,R.val.property.1⟩,by
      obtain ⟨S,hS⟩ := R.property
      exact ⟨asFibreAbove π S,Subtype.ext
        (congrArg (fun R : OrbitFibre T.exteriorKernel π.ker => R.val) hS)⟩⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun x : Set.range (kernelRestriction (T := T) π) => x.val.val) h))
  exact (Nat.card_le_card_of_injective f hf).trans
    (card_partial_restrictions_le_characters π T t hχ)

end Erdos1162.OrbitFibre
