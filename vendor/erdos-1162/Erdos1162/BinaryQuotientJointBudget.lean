module

public import Erdos1162.BinaryAbelianizationKernelBound
public import Erdos1162.NormalGenerationGapAbelianization
public import Erdos1162.RelativeBurnsideExact
import Mathlib.Tactic

/-!
# Center of a binary quotient over an elementary kernel

Let `Q = G / N` and let `β` be a homomorphism from `G` with abelian kernel, so `Q` is abelian if the
preimage of `Z(Q)` maps onto the codomain of `β`. For a homomorphism `f` on `Q` whose kernel is the
image of `ker β`, one has `|Z(Q)| = |f(Z(Q))| * |Z(Q) ∩ ker f|` in the finite case. For a 2-group
with elementary abelian `ker β`, the second factor is at most `2^d` if all ambient normal subgroups
inside `ker β` need at most `d` normal generators.
-/

public section

set_option autoImplicit false

open scoped commutatorElement

namespace Erdos1162

variable {G B H : Type} [Group G] [Group B] [Group H]

/-- If the center preimage covers the top and the original kernel is abelian,
the quotient is abelian. -/
theorem quotient_commutes_of_center_preimage_maps_top (beta : G →* B)
    [IsMulCommutative beta.ker] (N : Subgroup G) [N.Normal]
    (hfull : ((Subgroup.center (G ⧸ N)).comap (QuotientGroup.mk' N)).map beta = ⊤) :
    ∀ x y : G ⧸ N, x*y=y*x := by
  let q := QuotientGroup.mk' N
  let P := (Subgroup.center (G ⧸ N)).comap q
  have hP : beta.ker ⊔ P = ⊤ := by
    rw [sup_comm,←Subgroup.comap_map_eq,hfull,Subgroup.comap_top]
  intro x y
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective N x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective N y
  obtain ⟨k,hk,p,hp,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hP ▸ Subgroup.mem_top a)
  obtain ⟨l,hl,r,hr,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hP ▸ Subgroup.mem_top b)
  have hc : Commute (⟨k,hk⟩ : beta.ker) ⟨l,hl⟩ := by
    change (⟨k,hk⟩ : beta.ker) * ⟨l,hl⟩ = ⟨l,hl⟩ * ⟨k,hk⟩
    exact (inferInstance : IsMulCommutative beta.ker).is_comm.comm _ _
  have hkl : Commute (q k) (q l) := hc.map (q.comp beta.ker.subtype)
  have hpC (b : G ⧸ N) : Commute (q p) b :=
    ((Subgroup.mem_center_iff.mp (show q p ∈ Subgroup.center (G ⧸ N) from hp)) b).symm
  have hrC (b : G ⧸ N) : Commute (q r) b :=
    ((Subgroup.mem_center_iff.mp (show q r ∈ Subgroup.center (G ⧸ N) from hr)) b).symm
  rw [map_mul,map_mul]
  exact ((hkl.mul_right (hrC _).symm).mul_left (hpC _)).eq

theorem map_center_preimage_inf_ker
    (beta : G →* B) (N : Subgroup G) [N.Normal] (f : (G ⧸ N) →* H)
    (hker : f.ker = beta.ker.map (QuotientGroup.mk' N)) :
    (((Subgroup.center (G ⧸ N)).comap (QuotientGroup.mk' N)) ⊓ beta.ker).map
      (QuotientGroup.mk' N) = Subgroup.center (G ⧸ N) ⊓ f.ker := by
  let q := QuotientGroup.mk' N
  apply le_antisymm
  · rintro _ ⟨a,ha,rfl⟩
    exact ⟨ha.1,hker.symm ▸ ⟨a,ha.2,rfl⟩⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := (hker ▸ hx.2 : x ∈ beta.ker.map q)
    exact ⟨a,⟨hx.1,ha⟩,rfl⟩

/-- The exact center order splits into its top image and the surviving part
of the original pair kernel. -/
theorem binary_quotient_center_card_mul_card_kernel_intersection [Finite G] [Finite H]
    (beta : G →* B) (N : Subgroup G) [N.Normal] (f : (G ⧸ N) →* H)
    (hker : f.ker = beta.ker.map (QuotientGroup.mk' N)) :
    Nat.card (Subgroup.center (G ⧸ N)) * Nat.card (N ⊓ beta.ker : Subgroup G) =
      Nat.card ((Subgroup.center (G ⧸ N)).map f) *
        Nat.card (((Subgroup.center (G ⧸ N)).comap (QuotientGroup.mk' N)) ⊓ beta.ker : Subgroup G) := by
  let Z := Subgroup.center (G ⧸ N)
  let q := QuotientGroup.mk' N
  let P := Z.comap q
  let A := P ⊓ beta.ker
  have hmatch : q.ker ⊓ A = N ⊓ beta.ker := by
    have hP : q.ker ≤ P := by
      intro x hx
      change q x ∈ Z
      rw [MonoidHom.mem_ker.mp hx]
      exact Z.one_mem
    rw [show A = P ⊓ beta.ker from rfl,←inf_assoc,inf_eq_left.mpr hP,QuotientGroup.ker_mk']
  have hA := q.ker.relIndex_mul_card (K := A)
  rw [Subgroup.relIndex_ker,map_center_preimage_inf_ker beta N f hker,hmatch] at hA
  have hZ := f.ker.relIndex_mul_card (K := Z)
  rw [Subgroup.relIndex_ker,inf_comm] at hZ
  change Nat.card Z * Nat.card (N ⊓ beta.ker : Subgroup G) = Nat.card (Z.map f) * Nat.card A
  rw [←hZ,Nat.mul_assoc,hA]

/-- The relative Burnside denominator of the central lift in an elementary
kernel lies in the original quotient denominator. -/
theorem relativeBurnsideDenominator_center_inf_ker_le
    (beta : G →* B) (hpow : ∀ k : beta.ker, (k : G)^2 = 1)
    (N : Subgroup G) [N.Normal] :
    relativeBurnsideDenominator ((Subgroup.center (G ⧸ N)).comap (QuotientGroup.mk' N) ⊓ beta.ker)
      ≤ (QuotientGroup.mk' N).ker := by
  let q := QuotientGroup.mk' N
  let Z := Subgroup.center (G ⧸ N)
  apply Subgroup.normalClosure_le_normal
  rintro _ (⟨⟨g,a⟩,rfl⟩ | ⟨a,rfl⟩)
  · have ha : q a.val ∈ Z := a.property.1
    change ⁅g,a.val⁆ ∈ q.ker
    rw [MonoidHom.mem_ker,map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr ((Subgroup.mem_center_iff.mp ha) (q g))
  · change a.val^2 ∈ q.ker
    have hs : a.val^2 = 1 := hpow ⟨a.val,a.property.2⟩
    rw [MonoidHom.mem_ker,hs,map_one]

/-- In an actual quotient, the kernel part of its center contributes at most
one binary digit per ambient normal generator of its preimage in the pair kernel. -/
theorem binary_quotient_center_card_le_map_mul_pow [Finite G] [Finite H]
    (hG : IsPGroup 2 G) (beta : G →* B) (hpow : ∀ k : beta.ker, (k : G)^2 = 1)
    (N : Subgroup G) [N.Normal] (f : (G ⧸ N) →* H)
    (hker : f.ker = beta.ker.map (QuotientGroup.mk' N)) (d : ℕ)
    (hbound : ∀ (A : Subgroup G) [A.Normal], A ≤ beta.ker → normalGenerationNumber A ≤ d) :
    Nat.card (Subgroup.center (G ⧸ N)) ≤
      Nat.card ((Subgroup.center (G ⧸ N)).map f) * 2^d := by
  let q := QuotientGroup.mk' N
  let Z := Subgroup.center (G ⧸ N)
  let A := Z.comap q ⊓ beta.ker
  let D := relativeBurnsideDenominator A
  have hAmap : A.map q = Z ⊓ f.ker := map_center_preimage_inf_ker beta N f hker
  have hD : D ≤ q.ker := relativeBurnsideDenominator_center_inf_ker_le beta hpow N
  have hA : Nat.card (Z ⊓ f.ker : Subgroup (G ⧸ N)) ≤ 2^d := by
    rw [←hAmap,←Subgroup.relIndex_ker]
    have hDA : D.relIndex A = 2^normalGenerationNumber A := relativeBurnside_relIndex_eq_pow_normalGen hG A
    have h := Subgroup.relIndex_le_of_le_left hD (show D.relIndex A ≠ 0 by rw [hDA]; positivity)
    rw [hDA] at h
    exact h.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (hbound A inf_le_right))
  have hZ := f.ker.relIndex_mul_card (K := Z)
  rw [Subgroup.relIndex_ker,inf_comm] at hZ
  exact hZ.symm.trans_le (Nat.mul_le_mul_left _ hA)

end Erdos1162
