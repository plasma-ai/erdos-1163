module

public import Erdos1162.CenterlessOrbitLifts
public import Erdos1162.CenterlessKernelLifting

/-!
# Lifting quotient maps through a semisimple centerless kernel

Let `S i` be finite centerless simple groups indexed by a finite set `ι`. Every normal quotient of
their product is centerless (`centerless_semisimple_quotient`), and their product has at most
`2^|ι|` normal subgroups (`semisimple_normal_card_le`). If `π : U → Q` is onto with kernel
isomorphic to this product and `|Aut(S i)| ≤ A` for every `i`, then
`orbitQuotientMap_le_semisimple_centerless_kernel` gives
`|OrbitQuotientMap J U| ≤ 2^|ι| (1 + b(b+1)A)^|ι| |OrbitQuotientMap J Q|` for every `J ≤ S_b`.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

open Equiv

section Semisimple

variable {ι K : Type*} [Fintype ι] [Group K] {S : ι → Type*} [∀ i, Group (S i)]
  (e : K ≃* ∀ i, S i) (hsimple : ∀ i, IsSimpleGroup (S i))
  (hcenter : ∀ i, IsCenterless (S i))

include e hsimple hcenter

private theorem mem_semisimple_normal_iff (N : Subgroup K) [N.Normal] (x : K) :
    x ∈ N ↔ ∀ i, (∀ y ∈ N, e y i = 1) → e x i = 1 := by
  classical
  let A := N.map e.toMonoidHom
  have hA : A.Normal := Subgroup.Normal.map inferInstance e.toMonoidHom e.surjective
  have hx : e x ∈ A ↔ x ∈ N := by
    constructor
    · rintro ⟨a,ha,he⟩
      exact e.injective he ▸ ha
    · exact fun h => ⟨x,h,rfl⟩
  have hi (i : ι) : (∀ z ∈ A, z i = 1) ↔ ∀ y ∈ N, e y i = 1 := by
    constructor
    · exact fun h y hy => h (e y) ⟨y,hy,rfl⟩
    · rintro h z ⟨y,hy,rfl⟩
      exact h y hy
  have := hsimple
  have := hcenter
  rw [← hx,mem_iff_of_normal_pi A]
  simp only [hi]

/-- All normal quotients of a finite product of centerless simple factors
are centerless. -/
theorem centerless_semisimple_quotient (N : Subgroup K) [N.Normal] :
    IsCenterless (K ⧸ N) := by
  classical
  refine isCenterless_iff.mpr fun a ha => ?_
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N a
  apply (QuotientGroup.eq_one_iff x).mpr
  apply (mem_semisimple_normal_iff e hsimple hcenter N x).mpr
  intro i hi
  let f := (Pi.evalMonoidHom S i).comp e.toMonoidHom
  let q : K ⧸ N →* S i := QuotientGroup.lift N f (fun y hy => hi y hy)
  apply isCenterless_iff.mp (hcenter i)
  intro y
  have he := congrArg q (ha (QuotientGroup.mk' N (e.symm (Pi.mulSingle i y)))).eq
  rw [map_mul,map_mul] at he
  change e x i * e (e.symm (Pi.mulSingle i y)) i = e (e.symm (Pi.mulSingle i y)) i * e x i at he
  simpa only [commute_iff_eq,MulEquiv.apply_symm_apply,Pi.mulSingle_eq_same] using he

/-- Normal subgroups of a finite product of centerless simple groups are
encoded by the retained coordinates. -/
theorem semisimple_normal_card_le [Finite K] :
    Nat.card {N : Subgroup K // N.Normal} ≤ 2^Fintype.card ι := by
  classical
  let code (N : {N : Subgroup K // N.Normal}) (i : ι) := decide (∀ y ∈ N.val, e y i = 1)
  have hi : Function.Injective code := by
    intro N M h
    let : N.val.Normal := N.property
    let : M.val.Normal := M.property
    apply Subtype.ext
    ext x
    rw [mem_semisimple_normal_iff e hsimple hcenter N.val x,
      mem_semisimple_normal_iff e hsimple hcenter M.val x]
    have he (i : ι) : (∀ y ∈ N.val, e y i = 1) ↔ (∀ y ∈ M.val, e y i = 1) := by
      simpa only [code,decide_eq_decide] using congrFun h i
    simp only [he]
  simpa [Nat.card_fun,Nat.card_eq_fintype_card (α := ι),
    Nat.card_eq_fintype_card (α := Bool)] using Nat.card_le_card_of_injective code hi

end Semisimple

private theorem log_card_perm_subgroup_le (b : ℕ) (F : Subgroup (Perm (Fin b))) :
    Nat.log 2 (Nat.card F) ≤ b*(b+1) := by
  have hF : Nat.card F ≤ b.factorial := by
    simpa only [Nat.card_perm,Nat.card_fin] using F.card_le_card_group
  have hb : b ≤ 2^(b+1) := (Nat.le_succ b).trans (Nat.lt_two_pow_self (n := b+1)).le
  have hf := (Nat.factorial_le_pow b).trans (Nat.pow_le_pow_left hb b)
  calc
    _ ≤ Nat.log 2 ((2^(b+1))^b) := Nat.log_mono_right (hF.trans hf)
    _ = b*(b+1) := by rw [← pow_mul,Nat.log_pow (by decide),Nat.mul_comm (b+1) b]

/-- The cost of lifting through a semisimple local kernel is the cost of
its restriction. The quotient generators add no further factor. -/
theorem orbitQuotientMap_le_semisimple_centerless_kernel {b : ℕ} {U Q : Type} {ι : Type*}
    [Group U] [Group Q] [Finite U] [Finite Q] [Fintype ι]
    (J : Subgroup (Perm (Fin b))) (π : U →* Q) (hπ : Function.Surjective π)
    (S : ι → Type*) [∀ i, Group (S i)] [∀ i, Finite (S i)]
    (e : π.ker ≃* ∀ i, S i) (hsimple : ∀ i, IsSimpleGroup (S i))
    (hcenter : ∀ i, IsCenterless (S i)) (A : ℕ) (hA : ∀ i, Nat.card (MulAut (S i)) ≤ A) :
    Nat.card (OrbitQuotientMap J U) ≤
      (2^Fintype.card ι * (1+b*(b+1)*A)^Fintype.card ι) * Nat.card (OrbitQuotientMap J Q) := by
  apply orbitQuotientMap_le_centerless_kernel J π hπ
  · exact centerless_semisimple_quotient e hsimple hcenter
  · intro F _
    have := hsimple
    have := hcenter
    have h := card_orbitQuotientMap_le_of_mulEquiv_pi e hA (log_card_perm_subgroup_le b F)
    rw [Nat.card_eq_fintype_card (α := ι)] at h
    exact h.trans (Nat.mul_le_mul_right _ (semisimple_normal_card_le e hsimple hcenter))

end Erdos1162

/-- info: 'Erdos1162.orbitQuotientMap_le_semisimple_centerless_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.orbitQuotientMap_le_semisimple_centerless_kernel
