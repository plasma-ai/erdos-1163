module

public import Erdos1162.OrbitKernelComparison
public import Erdos1162.CenterlessSimpleProduct
import Mathlib.Tactic.Group

/-!
# Orbit quotient maps over centerless kernels

For a surjection `π : U → Q` whose kernel has only centerless normal quotients,
`restrictKernel_injective_of_centerless_quotients` shows that an orbit fibre over a fixed projected
fibre is determined by its kernel restriction. `orbitQuotientMap_le_centerless_kernel` deduces
`|OrbitQuotientMap J U| ≤ B · |OrbitQuotientMap J Q|` when the kernel has at most `B` orbit quotient
maps from every subgroup of `J`.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

open OrbitFibre

private theorem lift_kernel_conjugate {G U Q : Type} [Group G] [Group U] [Group Q]
    {J : Subgroup G} (π : U →* Q) {hπ : Function.Surjective π}
    {S : OrbitFibre J U} {T : OrbitFibre J Q} (he : quotientImage π hπ S = T)
    (z : G × U) (hz : z ∈ S.val) (a : G × π.ker) (ha : a ∈ (restrictKernel π S he).val) :
    ∃ a' ∈ (restrictKernel π S he).val,
      ((MonoidHom.id G).prodMap π.ker.subtype) a' =
        z * (((MonoidHom.id G).prodMap π.ker.subtype) a) * z⁻¹ := by
  let t := z*(a.1,a.2.val)*z⁻¹
  have ht : π t.2 = 1 := by
    change π (z.2*a.2.val*z.2⁻¹) = 1
    simp [show π a.2.val = 1 from a.2.property]
  exact ⟨(t.1,⟨t.2,ht⟩),S.val.mul_mem (S.val.mul_mem hz ha) (S.val.inv_mem hz),rfl⟩

/-- For a fixed projected fibre, the full kernel restriction determines the
lift if all normal quotients of the local kernel are centerless. -/
theorem restrictKernel_injective_of_centerless_quotients
    {G U Q : Type} [Group G] [Group U] [Group Q]
    {J : Subgroup G} (π : U →* Q) (hπ : Function.Surjective π)
    (hcenter : ∀ (N : Subgroup π.ker) [N.Normal], IsCenterless (π.ker ⧸ N))
    (T : OrbitFibre J Q) :
    Function.Injective (fun x : {S : OrbitFibre J U // quotientImage π hπ S = T} =>
      restrictKernel π x.val x.property) := by
  intro X Y he
  have eqSub {S S' : OrbitFibre J U} (hS : quotientImage π hπ S = T)
      (hS' : quotientImage π hπ S' = T)
      (hr : restrictKernel π S hS = restrictKernel π S' hS') : S.val ≤ S'.val := by
    let K := π.ker
    let R := restrictKernel π S hS
    let N := R.val.goursatSnd
    have hrange : Function.Surjective (Prod.snd ∘ R.val.subtype) := by
      intro y
      have hy : y ∈ R.val.map (MonoidHom.snd ..) := by rw [R.property.2]; exact Subgroup.mem_top _
      obtain ⟨a,ha,heq⟩ := hy
      exact ⟨⟨a,ha⟩,heq⟩
    let : N.Normal := Subgroup.normal_goursatSnd hrange
    let p := QuotientGroup.mk' N
    let j := (MonoidHom.id G).prodMap π.ker.subtype
    intro z hz
    have hpz : ((MonoidHom.id G).prodMap π) z ∈
        S'.val.map ((MonoidHom.id G).prodMap π) := by
      have hm := congrArg Subtype.val (hS.trans hS'.symm)
      change S.val.map ((MonoidHom.id G).prodMap π) = S'.val.map ((MonoidHom.id G).prodMap π) at hm
      rw [← hm]
      exact ⟨z,hz,rfl⟩
    obtain ⟨z',hz',heq⟩ := hpz
    have hleft : z'.1 = z.1 := congrArg (fun a : G × Q => a.1) heq
    have hright : π z'.2 = π z.2 := congrArg Prod.snd heq
    let k : K := ⟨z.2*z'.2⁻¹,by change π (z.2*z'.2⁻¹) = 1; simp [hright]⟩
    have hd : z*z'⁻¹ = (1,k.val) := by
      apply Prod.ext
      · change z.1*z'.1⁻¹ = 1
        simp [hleft]
      · rfl
    have hconj (a : G × K) (ha : a ∈ R.val) :
        ∃ a' ∈ R.val, j a' = (1,k.val)*j a*(1,k.val)⁻¹ := by
      have ha' : a ∈ (restrictKernel π S' hS').val := by rwa [← hr]
      obtain ⟨c,hc,hcj⟩ := lift_kernel_conjugate π hS' z'⁻¹ (S'.val.inv_mem hz') a ha'
      have hc' : c ∈ R.val := by
        change c ∈ (restrictKernel π S hS).val
        rwa [hr]
      obtain ⟨d,hdmem,hdj⟩ := lift_kernel_conjugate π hS z hz c hc'
      refine ⟨d,hdmem,?_⟩
      rw [← hd]
      calc
        _ = z*j c*z⁻¹ := hdj
        _ = z*(z'⁻¹*j a*(z'⁻¹)⁻¹)*z⁻¹ := by rw [hcj]
        _ = _ := by group
    have hcentral : ∀ v : K ⧸ N, p k*v = v*p k := by
      intro q
      obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective N q
      obtain ⟨⟨⟨g,v⟩,hgv⟩,hy⟩ := hrange y
      change v = y at hy
      subst y
      obtain ⟨a,ha,he⟩ := hconj (g,v) hgv
      have he' : a = (g,k*v*k⁻¹) := by
        apply Prod.ext
        · simpa [j] using congrArg Prod.fst he
        · apply Subtype.ext
          exact congrArg Prod.snd he
      have hcomm : k*v*(v*k)⁻¹ ∈ N := by
        apply Subgroup.mem_goursatSnd.mpr
        have hm := R.val.mul_mem ha (R.val.inv_mem hgv)
        rw [he'] at hm
        have hp : (g,k*v*k⁻¹)*(g,v)⁻¹ = ((1:G),k*v*(v*k)⁻¹) := by
          apply Prod.ext
          · change g*g⁻¹ = 1
            simp
          · change k*v*k⁻¹*v⁻¹ = k*v*(v*k)⁻¹
            group
        exact hp ▸ hm
      have hq : p (k*v*(v*k)⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hcomm
      simpa only [map_mul,map_inv,mul_inv_eq_one] using hq
    have hk : k ∈ N := (QuotientGroup.eq_one_iff _).mp (isCenterless_iff.mp (hcenter N) (p k) hcentral)
    have hk' : (1,k) ∈ (restrictKernel π S' hS').val := by
      rw [← hr]
      exact Subgroup.mem_goursatSnd.mp hk
    have hpair : (1,k.val) ∈ S'.val := hk'
    rw [← hd] at hpair
    simpa only [inv_mul_cancel_right] using S'.val.mul_mem hpair hz'
  exact Subtype.ext (Subtype.ext (le_antisymm (eqSub X.property Y.property he)
    (eqSub Y.property X.property he.symm)))

/-- A fixed projected fibre charges one full kernel fibre when normal
quotients of the local kernel are centerless. -/
theorem orbitQuotientMap_le_centerless_kernel
    {G U Q : Type} [Group G] [Group U] [Group Q] [Finite G] [Finite U] [Finite Q]
    (J : Subgroup G) (π : U →* Q) (hπ : Function.Surjective π)
    (hcenter : ∀ (N : Subgroup π.ker) [N.Normal], IsCenterless (π.ker ⧸ N))
    (B : ℕ) (hB : ∀ F : Subgroup G, F ≤ J → Nat.card (OrbitQuotientMap F π.ker) ≤ B) :
    Nat.card (OrbitQuotientMap J U) ≤ B * Nat.card (OrbitQuotientMap J Q) := by
  classical
  let : Fintype (OrbitFibre J Q) := Fintype.ofFinite _
  rw [card_orbitQuotientMap_eq_fibre,card_orbitQuotientMap_eq_fibre]
  let f := quotientImage (J := J) π hπ
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  have bound (T : OrbitFibre J Q) : Nat.card (OrbitFibre T.exteriorKernel π.ker) ≤ B := by
    rw [← card_orbitQuotientMap_eq_fibre]
    apply hB
    intro g hg
    rw [← T.property.1]
    exact ⟨(g,1),hg,rfl⟩
  have hf (T : OrbitFibre J Q) : Nat.card {S : OrbitFibre J U // f S = T} ≤ B :=
    (Nat.card_le_card_of_injective _ (restrictKernel_injective_of_centerless_quotients π hπ hcenter T)).trans
      (bound T)
  exact (Finset.sum_le_sum (fun T _ => hf T)).trans_eq (by
    simp [← Nat.card_eq_fintype_card,mul_comm])

end Erdos1162

/-- info: 'Erdos1162.orbitQuotientMap_le_centerless_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.orbitQuotientMap_le_centerless_kernel
