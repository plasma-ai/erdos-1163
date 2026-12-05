module

public import Erdos1162.BinaryFrameMiddleRank
public import Erdos1162.BinaryKernelAugmentation
public import Erdos1162.BinarySmallOrderStructure

/-!
# Quotient centers over a sixteen-block pair top of order sixteen

A quotient is abelian if the preimage of its center surjects onto the pair top. Suppose a 2-group
`U` has a transitive top of order sixteen on sixteen pair blocks and a block kernel of order at most
2048. If every normal subgroup of `U` contained in the kernel with normal generation number at least
six has order at least 2048, `quotient_center_le_256_of_top_order_sixteen` bounds the center of
every nonabelian quotient by 256.
-/

public section

set_option autoImplicit false

open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open Equiv MulAction

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 16))
  [IsPretransitive F.blockPerm.range (Fin 16)]

omit [Finite X] [IsPretransitive F.blockPerm.range (Fin 16)] in
/-- A quotient is abelian if its center preimage surjects onto the pair top. -/
private theorem quotient_commutes_of_full_center_top (N : Subgroup U) [N.Normal]
    (hfull : ((Subgroup.center (U ⧸ N)).comap (QuotientGroup.mk' N)).map F.blockPerm.rangeRestrict = ⊤) :
    ∀ a b : U ⧸ N, a*b=b*a := by
  let q := QuotientGroup.mk' N
  let P := (Subgroup.center (U ⧸ N)).comap q
  have hs : F.blockKernel ⊔ P = ⊤ := by
    change F.blockPerm.ker ⊔ P = ⊤
    rw [← MonoidHom.ker_rangeRestrict F.blockPerm,sup_comm,← Subgroup.comap_map_eq,hfull,Subgroup.comap_top]
  intro a b
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N a
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective N b
  obtain ⟨k,hk,p,hp,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hs ▸ Subgroup.mem_top x)
  obtain ⟨l,hl,r,hr,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hs ▸ Subgroup.mem_top y)
  have hkl : Commute (q k) (q l) := by
    change q k * q l = q l * q k
    have he : (⟨k,hk⟩ : F.blockKernel) * ⟨l,hl⟩ = ⟨l,hl⟩ * ⟨k,hk⟩ := by
      apply F.displacementVector_injective
      rw [map_mul,map_mul,mul_comm]
    have h := congrArg (fun a : F.blockKernel => q a.val) he
    change q (k*l) = q (l*k) at h
    simpa only [map_mul] using h
  have hpC (b : U ⧸ N) : Commute (q p) b :=
    ((Subgroup.mem_center_iff.mp (show q p ∈ Subgroup.center (U ⧸ N) from hp)) b).symm
  have hrC (b : U ⧸ N) : Commute (q r) b :=
    ((Subgroup.mem_center_iff.mp (show q r ∈ Subgroup.center (U ⧸ N) from hr)) b).symm
  rw [map_mul,map_mul]
  exact ((hkl.mul_right (hrC _).symm).mul_left (hpC _)).eq

/-- The actual center has order at most 256 if the pair kernel has at most
2048 elements and every head-six kernel axis has at least 2048 elements. -/
theorem quotient_center_le_256_of_top_order_sixteen
    (hU : IsPGroup 2 U) (hTop : Nat.card F.blockPerm.range = 16) (hK : Nat.card F.blockKernel ≤ 2048)
    (hhead : ∀ (A : Subgroup U) [A.Normal], A ≤ F.blockKernel →
      6 ≤ normalGenerationNumber A → 2048 ≤ Nat.card A)
    (N : Subgroup U) [N.Normal] (hnonab : ¬ ∀ a b : U ⧸ N, a*b=b*a) :
    Nat.card (Subgroup.center (U ⧸ N)) ≤ 256 := by
  let q := QuotientGroup.mk' N
  let Z := Subgroup.center (U ⧸ N)
  let P := Z.comap q
  let A := P ⊓ F.blockKernel
  let f := F.blockPerm.rangeRestrict
  let J := P.map f
  let D := relativeBurnsideDenominator A
  have hq := QuotientGroup.mk'_surjective N
  have hqK : q.ker = N := QuotientGroup.ker_mk' N
  have hfull : J ≠ ⊤ := fun he => hnonab (F.quotient_commutes_of_full_center_top N he)
  have hN : N ≤ P := by
    intro u hu
    change q u ∈ Z
    have he : q u = 1 := MonoidHom.mem_ker.mp (hqK.symm ▸ hu)
    rw [he]
    exact Z.one_mem
  have hPZ : Nat.card Z * Nat.card N = Nat.card P := by
    have hPmap : P.map q = Z := Subgroup.map_comap_eq_self_of_surjective hq Z
    have hPi : N.relIndex P = Nat.card Z := by
      rw [← hPmap,← Subgroup.relIndex_ker,hqK]
    have hc := N.relIndex_mul_card (K := P)
    rwa [hPi,inf_eq_left.mpr hN] at hc
  have hPA : Nat.card J * Nat.card A = Nat.card P := by
    have hc := F.blockPerm.ker.relIndex_mul_card (K := P)
    rw [← MonoidHom.ker_rangeRestrict,Subgroup.relIndex_ker,
      MonoidHom.ker_rangeRestrict,inf_comm] at hc
    exact hc
  have hDN : D ≤ N := by
    apply Subgroup.normalClosure_le_normal
    rintro _ (⟨⟨g,a⟩,rfl⟩ | ⟨a,rfl⟩)
    · have ha : q a.val ∈ Z := a.property.1
      change ⁅g,a.val⁆ ∈ N
      rw [← hqK,MonoidHom.mem_ker,map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.mpr ((Subgroup.mem_center_iff.mp ha) (q g))
    · have he : a.val^2 = 1 :=
        congrArg Subtype.val (F.bits_square_eq_one ⟨a.val,a.property.2⟩)
      change a.val^2 ∈ N
      rw [he]
      exact N.one_mem
  have hDA : 2^normalGenerationNumber A * Nat.card D = Nat.card A := by
    have hc := D.relIndex_mul_card (K := A)
    have hle := relativeBurnsideDenominator_le A
    rw [inf_eq_left.mpr hle] at hc
    change (relativeBurnsideDenominator A).relIndex A * Nat.card D = Nat.card A at hc
    rwa [relativeBurnside_relIndex_eq_pow_normalGen hU] at hc
  have hBound : Nat.card Z ≤ Nat.card J * 2^normalGenerationNumber A := by
    apply Nat.le_of_mul_le_mul_right (c := Nat.card N) _ Nat.card_pos
    calc
      Nat.card Z * Nat.card N = Nat.card P := hPZ
      _ = (Nat.card J * 2^normalGenerationNumber A) * Nat.card D := by
        rw [Nat.mul_assoc,hDA,hPA]
      _ ≤ _ := Nat.mul_le_mul_left _ (Subgroup.card_le_of_le hDN)
  have hAupper : normalGenerationNumber A ≤ 6 := by
    have h := F.normalGen_le_choose_half_of_le_ker hU 4 (by simp) A inf_le_right
    exact h.trans (by decide)
  have hJupper : Nat.card J ≤ 8 := by
    have hi := J.one_lt_index_of_ne_top hfull
    have hc := J.index_mul_card
    rw [hTop] at hc
    have h := Nat.mul_le_mul_right (Nat.card J) (show 2 ≤ J.index from hi)
    rw [hc] at h
    omega
  by_cases hsmall : Nat.card J ≤ 4
  · exact hBound.trans ((Nat.mul_le_mul hsmall
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hAupper)).trans (by decide))
  · have hJeight : Nat.card J = 8 := by
      obtain ⟨k,hk⟩ := ((hU.of_surjective f F.blockPerm.rangeRestrict_surjective).to_subgroup J).exists_card_eq
      have hkLe : k ≤ 3 := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
        (by simpa only [← hk] using hJupper)
      have hkGe : 3 ≤ k := by
        by_contra! h
        have hb : 2^k ≤ 2^2 := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
        exact hsmall (hk ▸ hb)
      rw [hk,show k = 3 by omega]
      rfl
    have hnoncomm : ¬ IsMulCommutative (U ⧸ N) := fun h => hnonab h.is_comm.comm
    have hidx : 4 ≤ P.index := by
      change 4 ≤ (Z.comap q).index
      rw [Z.index_comap_of_surjective hq]
      exact four_le_index_center_of_not_isMulCommutative hnoncomm
    have hUcard : Nat.card U = 16 * Nat.card F.blockKernel := by
      have hc := Subgroup.card_ker_mul_card_range F.blockPerm
      rw [hTop] at hc
      exact hc.symm.trans (Nat.mul_comm _ _)
    have hAP : Nat.card A ≤ 1024 := by
      have hc := Nat.mul_le_mul_right (Nat.card P) hidx
      rw [P.index_mul_card,← hPA,hJeight,hUcard] at hc
      omega
    have hAupper' : normalGenerationNumber A ≤ 5 := by
      by_contra! h
      have hlarge := hhead A inf_le_right h
      omega
    exact hBound.trans ((Nat.mul_le_mul hJupper
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hAupper')).trans (by decide))

end Erdos1162.CyclicBlockCoordinates
