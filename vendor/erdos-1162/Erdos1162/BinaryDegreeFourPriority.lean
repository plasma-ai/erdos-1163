module

public import Erdos1162.BinarySmallOrderStructure
public import Erdos1162.NormalSubgroupPriority
import Erdos1162.DihedralBlock
import Erdos1162.PermutationSylow
import Mathlib.Tactic

/-!
# Normal generation and priority packets in degree four

A 2-subgroup of `S_4` has order at most eight. In a transitive one, proper normal subgroups have
normal generation number at most one and all normal subgroups at most two, so a normal subgroup
needing more than one normal generator is the whole group, with excess one
(`hasExcess_one_and_eq_top_of_degree_four`). Nonabelian quotients have commutator and centralizer
logarithms one, and the priority-one packet takes the full quotient
(`degreeFour_normalPriority_one_packet`).
-/

public section

open Equiv

namespace Erdos1162.BinaryNormalF

/-- A binary permutation group on four points has order at most eight. -/
theorem card_le_eight_of_isPGroup_degree_four (G : Subgroup (Perm (Fin 4)))
    (hG : IsPGroup 2 G) : Nat.card G ≤ 8 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P,hP⟩ := hG.exists_le_sylow
  have hcard : Nat.card P = 8 := by
    rw [P.card_eq_multiplicity, Nat.card_perm, Nat.card_fin]
    decide +kernel
  exact (Subgroup.card_le_of_le hP).trans_eq hcard

private theorem degreeFour_card_eq_four_of_commutative (G : Subgroup (Perm (Fin 4)))
    [MulAction.IsPretransitive G (Fin 4)] [IsMulCommutative G] : Nat.card G = 4 := by
  let f (g : G) := g.val (0 : Fin 4)
  have hs : Function.Surjective f := fun x => MulAction.exists_smul_eq G 0 x
  have hi : Function.Injective f := by
    intro g h he
    apply Subtype.ext
    apply Equiv.ext
    intro x
    obtain ⟨u,hu⟩ := hs x
    change g.val x = h.val x
    change u.val (0 : Fin 4) = x at hu
    rw [← hu]
    have hgu : g.val (u.val 0) = u.val (g.val 0) :=
      congrArg (fun a : G => a.val (0 : Fin 4)) (mul_comm' g u)
    have hhu : h.val (u.val 0) = u.val (h.val 0) :=
      congrArg (fun a : G => a.val (0 : Fin 4)) (mul_comm' h u)
    rw [hgu,hhu]
    exact congrArg (fun y : Fin 4 => u.val y) he
  rw [Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩),Nat.card_fin]

private theorem degreeFour_twice_normal_card_le (G : Subgroup (Perm (Fin 4)))
    (N : Subgroup G) (hproper : N ≠ ⊤) : 2 * Nat.card N ≤ Nat.card G := by
  rw [← N.index_mul_card]
  exact Nat.mul_le_mul_right _ (N.one_lt_index_of_ne_top hproper)

/-- A proper normal subgroup of the original transitive four-point action
needs at most one ambient normal generator. -/
theorem degreeFour_proper_normalGen_le_one (G : Subgroup (Perm (Fin 4))) (hG : IsPGroup 2 G)
    [MulAction.IsPretransitive G (Fin 4)] (N : Subgroup G) [N.Normal] (hproper : N ≠ ⊤) :
    normalGenerationNumber N ≤ 1 := by
  apply normalGen_le_of_card_le_relativeBurnside_card hG N
  let D := Subgroup.normalClosure (relativeBurnsideDefects N)
  change Nat.card N ≤ 2 * Nat.card D
  have ht := degreeFour_twice_normal_card_le G N hproper
  have hGcard := card_le_eight_of_isPGroup_degree_four G hG
  have hNcard : Nat.card N ≤ 4 := by omega
  have hDpos : 0 < Nat.card D := Nat.card_pos
  by_cases hNsmall : Nat.card N ≤ 2
  · omega
  · have hnoncomm : ¬ IsMulCommutative G := by
      intro hc
      let := hc
      have hc' := degreeFour_card_eq_four_of_commutative G
      omega
    have hz := (commutator_eq_center_card_two_of_binary_card_le_eight hG hGcard hnoncomm).2
    have hnot : ¬ N ≤ Subgroup.center G := by
      intro hN
      have hcard := Subgroup.card_le_of_le hN
      omega
    have hD : 2 ≤ Nat.card D := two_le_relativeBurnside_card_of_not_le_center N hnot
    omega

/-- All original four-point normal subgroups have ambient normal generator number at most two. -/
theorem degreeFour_normalGen_le_two (G : Subgroup (Perm (Fin 4))) (hG : IsPGroup 2 G)
    [MulAction.IsPretransitive G (Fin 4)] (N : Subgroup G) [N.Normal] : normalGenerationNumber N ≤ 2 := by
  by_cases htop : N = ⊤
  · subst N
    apply normalGen_le_of_card_le_relativeBurnside_card hG ⊤
    let D := Subgroup.normalClosure (relativeBurnsideDefects (⊤ : Subgroup G))
    change Nat.card (⊤ : Subgroup G) ≤ 4 * Nat.card D
    rw [Subgroup.card_top]
    by_cases hc : IsMulCommutative G
    · let := hc
      have hcard := degreeFour_card_eq_four_of_commutative G
      have hDpos : 0 < Nat.card D := Nat.card_pos
      omega
    · have hnot : ¬ (⊤ : Subgroup G) ≤ Subgroup.center G := fun ht =>
        hc (Subgroup.center_eq_top_iff.mp (top_unique ht))
      have hD : 2 ≤ Nat.card D := two_le_relativeBurnside_card_of_not_le_center ⊤ hnot
      have hcard := card_le_eight_of_isPGroup_degree_four G hG
      omega
  · exact (degreeFour_proper_normalGen_le_one G hG N htop).trans (by decide)

/-- If a normal subgroup of a transitive four-point binary group needs more
than one normal generator, the excess is one and every such subgroup is the whole group. -/
theorem hasExcess_one_and_eq_top_of_degree_four (G : Subgroup (Perm (Fin 4)))
    (hG : IsPGroup 2 G) [MulAction.IsPretransitive G (Fin 4)]
    (h : ∃ N : Subgroup G, N.Normal ∧ 1 < (normalGenerationNumber N : ℝ)) :
    HasExcess G 4 1 ∧
      ∀ V : Subgroup G, V.Normal → 1 < (normalGenerationNumber V : ℝ) → V = ⊤ := by
  obtain ⟨N,hN,hNhigh⟩ := h
  have hbound := degreeFour_normalGen_le_two G hG N
  have hhigh : 1 < normalGenerationNumber N := by exact_mod_cast hNhigh
  have htwo : normalGenerationNumber N = 2 := by omega
  constructor
  · refine ⟨⟨N,hN,by norm_num [htwo]⟩, fun V hV => ?_⟩
    have hVbound := degreeFour_normalGen_le_two G hG V
    norm_num
    exact_mod_cast hVbound
  · intro V hV hVhigh
    by_contra hproper
    have hVbound := degreeFour_proper_normalGen_le_one G hG V hproper
    exact (not_lt_of_ge (show (normalGenerationNumber V : ℝ) ≤ 1 by exact_mod_cast hVbound)) hVhigh

private theorem degreeFour_dihedral_center_le_pair_ker :
    Subgroup.center dihedralBlock ≤ dihedralBlockQuotient.ker := by
  let a : dihedralBlock := ⟨swap 0 1, Subgroup.mem_centralizer_singleton_iff.mpr (by decide +kernel)⟩
  let b : dihedralBlock :=
    ⟨swap 0 2 * swap 1 3, Subgroup.mem_centralizer_singleton_iff.mpr (by decide +kernel)⟩
  have htest : ∀ g : Perm (Fin 4), a.val * g = g * a.val → b.val * g = g * b.val →
      dihedralPairBits g = 1 := by decide +kernel
  intro g hg
  change dihedralPairBits g.val = 1
  exact htest g.val (congrArg Subtype.val (Subgroup.mem_center_iff.mp hg a))
    (congrArg Subtype.val (Subgroup.mem_center_iff.mp hg b))

/-- The actual nonabelian quotient of a four-point binary group has full-subgroup
central and commutator logarithms equal to one. -/
theorem degreeFour_quotient_top_logs (G : Subgroup (Perm (Fin 4))) (hG : IsPGroup 2 G)
    (N : Subgroup G) [N.Normal] (hnonab : ¬ ∀ x y : G ⧸ N, x*y = y*x) :
    commutatorLog (⊤ : Subgroup (G ⧸ N)) = 1 ∧ centralizerLog (⊤ : Subgroup (G ⧸ N)) = 1 := by
  let Q := G ⧸ N
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hQ : IsPGroup 2 Q := hG.to_quotient N
  have hnoncomm : ¬ IsMulCommutative Q := fun h => hnonab h.is_comm.comm
  have hGle := card_le_eight_of_isPGroup_degree_four G hG
  have hQle : Nat.card Q ≤ 8 := (Nat.le_of_dvd Nat.card_pos N.card_quotient_dvd_card).trans hGle
  have hQcard : Nat.card Q = 8 := by
    obtain ⟨k,hk⟩ := hQ.exists_card_eq
    have hpow : 2 ^ k ≤ 2 ^ 3 := hk ▸ hQle
    have hk3 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
    have hklo : 2 ≤ k := by
      by_contra! hsmall
      have hdvd : Nat.card Q ∣ 2 := by
        rw [hk]
        interval_cases k <;> decide +kernel
      let : IsCyclic Q := isCyclic_of_card_dvd_prime hdvd
      exact hnoncomm inferInstance
    have hne : k ≠ 2 := fun he =>
      hnoncomm (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (hk.trans (by rw [he])))
    rw [hk, show k = 3 by omega]
    decide +kernel
  have hindex := N.index_mul_card
  change Nat.card Q * Nat.card N = Nat.card G at hindex
  rw [hQcard] at hindex
  have hNpos : 0 < Nat.card N := Nat.card_pos
  have hN : N = ⊥ := Subgroup.eq_bot_of_card_eq N (by omega)
  have hGcard : Nat.card G = 8 := by omega
  have hDcard : Nat.card dihedralBlock = 8 := card_profileOrbitNormalizer (0 : Fin 6)
  have hSylowCard : 8 = 2 ^ (Nat.card (Perm (Fin 4))).factorization 2 := by
    rw [Nat.card_perm, Nat.card_fin]
    decide +kernel
  let P : Sylow 2 (Perm (Fin 4)) := Sylow.ofCard G (hGcard.trans hSylowCard)
  let D : Sylow 2 (Perm (Fin 4)) := Sylow.ofCard dihedralBlock (hDcard.trans hSylowCard)
  let e : Q ≃* dihedralBlock :=
    ((QuotientGroup.quotientMulEquivOfEq hN).trans QuotientGroup.quotientBot).trans (P.equiv D)
  have hc : Nat.card (commutator Q) = 2 := by
    have hker : commutator dihedralBlock ≤ dihedralBlockQuotient.ker := by
      rw [← Subgroup.map_eq_bot_iff, map_commutator_of_surjective dihedralBlockQuotient_surjective]
      exact (commutator_eq_bot_iff _).mpr inferInstance
    have he : Nat.card (commutator Q) = Nat.card (commutator dihedralBlock) := by
      rw [Nat.card_congr (e.subgroupMap (commutator Q)).toEquiv,
        map_commutator_of_surjective e.surjective]
    have hle := (Subgroup.card_le_of_le hker).trans_eq dihedralBlockQuotient_card_ker
    have hbot : commutator Q ≠ ⊥ := fun h => hnoncomm ((commutator_eq_bot_iff Q).mp h)
    have hge := (Subgroup.one_lt_card_iff_ne_bot _).mpr hbot
    omega
  have hz : Nat.card (Subgroup.center Q) = 2 := by
    let : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by rw [hQcard]; decide +kernel)
    let : Nontrivial (Subgroup.center Q) := hQ.center_nontrivial
    have hge : 1 < Nat.card (Subgroup.center Q) := Finite.one_lt_card
    have hle := (Subgroup.card_le_of_le degreeFour_dihedral_center_le_pair_ker).trans_eq
      dihedralBlockQuotient_card_ker
    have he := Nat.card_congr (Subgroup.centerCongr e).toEquiv
    omega
  rw [commutatorLog_top, centralizerLog_top, hc, hz, Nat.cast_ofNat]
  constructor <;> exact Real.logb_self_eq_one one_lt_two

/-- The priority-one packet in degree four takes the full literal quotient. -/
theorem degreeFour_normalPriority_one_packet (G : Subgroup (Perm (Fin 4))) (hG : IsPGroup 2 G)
    (N : {K : Subgroup G // K.Normal}) (hpriority : priority 4 G N = 1) :
    let : N.val.Normal := N.property
    ∃ F : Subgroup (G ⧸ N.val), F.Normal ∧ F = ⊤ ∧
      commutatorLog F + centralizerLog F ≤ 2 ∧ centralizerLog F ≤ 1 := by
  let : N.val.Normal := N.property
  have hnoncomm := ((priority_eq_one_iff (n := 4) N.val).mp hpriority).1
  have hnonab : ¬ ∀ x y : G ⧸ N.val, x*y = y*x := fun h => hnoncomm ⟨⟨h⟩⟩
  obtain ⟨hc,hz⟩ := degreeFour_quotient_top_logs G hG N.val hnonab
  exact ⟨⊤,inferInstance,rfl,by rw [hc,hz]; norm_num,hz.le⟩

/-- info: 'Erdos1162.BinaryNormalF.hasExcess_one_and_eq_top_of_degree_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasExcess_one_and_eq_top_of_degree_four

/-- info: 'Erdos1162.BinaryNormalF.degreeFour_normalPriority_one_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms degreeFour_normalPriority_one_packet

end Erdos1162.BinaryNormalF
