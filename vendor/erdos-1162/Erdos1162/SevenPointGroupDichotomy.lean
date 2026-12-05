module

public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.GroupAction.Transitive
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.NormNum

/-! The Sylow classification of transitive seven-point subgroups in an order 168 group. -/

@[expose] public section

set_option autoImplicit false

open MulAction

namespace Erdos1162

private theorem seven_dvd_card_of_pretransitive {G X : Type*} [Group G] [MulAction G X]
    [IsPretransitive G X] (hX : Nat.card X = 7) : 7 ∣ Nat.card G := by
  let : Nonempty X := (Nat.card_ne_zero.mp (hX ▸ (by decide : 7 ≠ 0))).1
  let x : X := Classical.choice inferInstance
  rw [← hX, ← index_stabilizer_of_transitive G x]
  exact (stabilizer G x).index_dvd_card

private theorem pretransitive_of_card_seven {G X : Type*} [Group G] [Finite G]
    [MulAction G X] [FaithfulSMul G X] (hG : Nat.card G = 7)
    (hX : Nat.card X = 7) : IsPretransitive G X := by
  classical
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let : Finite X := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨g,hg⟩ := exists_ne (1 : G)
  have hmove : ∃ x : X, g • x ≠ x := by
    by_contra! h
    exact hg (eq_of_smul_eq_smul fun x => (h x).trans (one_smul G x).symm)
  obtain ⟨x,hx⟩ := hmove
  have hd : (orbit G x).ncard ∣ 7 := by
    rw [← index_stabilizer G x, ← hG]
    exact (stabilizer G x).index_dvd_card
  have hn : 1 < (orbit G x).ncard :=
    (Set.one_lt_ncard (Set.toFinite _)).mpr ⟨g • x,⟨g,rfl⟩,x,mem_orbit_self x,hx⟩
  have hcard := (Nat.prime_seven.dvd_iff_eq hn.ne').mp hd
  exact (isPretransitive_iff_orbit_eq_univ (G := G) x).mpr ((Set.eq_univ_iff_ncard _).mpr
    (hcard.symm.trans hX.symm))

private theorem seven_sylow_card {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 7)]
    (hG : Nat.card G ∣ 168) (h₇ : 7 ∣ Nat.card G) (P : Sylow 7 G) :
    Nat.card P = 7 := by
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp P.isPGroup'
  have hd := P.dvd_card_of_dvd_card h₇
  have h1 : k ≠ 0 := by
    intro h
    rw [hk,h,pow_zero] at hd
    exact (by decide : ¬ 7 ∣ 1) hd
  have h2 : k < 2 := by
    by_contra! h
    have hpow : 7^2 ∣ Nat.card P := hk ▸ pow_dvd_pow 7 h
    exact (by decide : ¬ (7^2 : ℕ) ∣ 168)
      (hpow.trans (P.1.card_subgroup_dvd_card.trans hG))
  have hk1 : k = 1 := by omega
  rw [hk,hk1,pow_one]

private theorem seven_sylow_index {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 7)]
    (hG : Nat.card G ∣ 168) (h₇ : 7 ∣ Nat.card G) (P : Sylow 7 G) :
    P.index ∣ 24 := by
  have h := P.card_mul_index
  rw [seven_sylow_card hG h₇ P] at h
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 7)
    (show 7 * P.index ∣ 7 * 24 from h ▸ hG)

private theorem seven_sylow_count {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 7)]
    (hG : Nat.card G ∣ 168) (h₇ : 7 ∣ Nat.card G) :
    Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 := by
  obtain ⟨P⟩ : Nonempty (Sylow 7 G) := inferInstance
  have hd := P.card_dvd_index.trans (seven_sylow_index hG h₇ P)
  have hc := card_sylow_modEq_one 7 G
  have hcheck : ∀ n ∈ (24 : ℕ).divisors, n % 7 = 1 → n = 1 ∨ n = 8 := by decide
  exact hcheck _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩) hc

private theorem pretransitive_of_nontrivial_normal_on_seven {G X : Type*} [Group G] [Finite G] [MulAction G X]
    [FaithfulSMul G X] [IsPretransitive G X] (hX : Nat.card X = 7)
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) : IsPretransitive N X := by
  let : IsPreprimitive G X := IsPreprimitive.of_prime_card (hX ▸ Nat.prime_seven)
  have hmov : fixedPoints N X ≠ Set.univ := by
    intro h
    apply hN
    apply eq_bot_iff.mpr
    intro g hg
    show g = 1
    apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
    intro x
    have hx : (⟨g,hg⟩ : N) • x = x :=
      mem_fixedPoints.mp (h.symm ▸ Set.mem_univ x) ⟨g,hg⟩
    exact (show g • x = x from hx).trans (one_smul G x).symm
  exact IsQuasiPreprimitive.isPretransitive_of_normal hmov

private theorem seven_dvd_card_of_normal {G X : Type*} [Group G] [Finite G] [MulAction G X]
    [FaithfulSMul G X] [IsPretransitive G X] (hX : Nat.card X = 7)
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) : 7 ∣ Nat.card N := by
  let : IsPretransitive N X := pretransitive_of_nontrivial_normal_on_seven hX N hN
  exact seven_dvd_card_of_pretransitive (G := N) hX

private theorem natCard_ne_one {G : Type*} [Group G] [Finite G] :
    Nat.card {x : G // x ≠ 1} = Nat.card G - 1 := by
  classical
  let : Fintype G := Fintype.ofFinite G
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

private theorem two_sylow_card_of_fifty_six {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 2)] (hG : Nat.card G = 56) (P : Sylow 2 G) : Nat.card P = 8 := by
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp P.isPGroup'
  have hd : 2^3 ∣ Nat.card P :=
    P.pow_dvd_card_of_pow_dvd_card (hG ▸ (by decide : (2^3 : ℕ) ∣ 56))
  have h4 : k < 4 := by
    by_contra! h
    have hpow : 2^4 ∣ Nat.card P := hk ▸ pow_dvd_pow 2 h
    exact (by decide : ¬ (2^4 : ℕ) ∣ 56)
      (hpow.trans (hG ▸ P.1.card_subgroup_dvd_card))
  have hk3 : k = 3 := by
    rw [hk] at hd
    interval_cases k <;> norm_num at hd
    rfl
  rw [hk,hk3]
  norm_num

private theorem unique_sylow_two_of_order_fifty_six {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 7)] [Fact (Nat.Prime 2)] (hG : Nat.card G = 56)
    (hcount : Nat.card (Sylow 7 G) = 8) : Subsingleton (Sylow 2 G) := by
  classical
  have hcard (P : Sylow 7 G) : Nat.card P = 7 :=
    seven_sylow_card (hG ▸ (by decide : 56 ∣ 168)) (hG ▸ (by decide : 7 ∣ 56)) P
  let A := {g : G // orderOf g = 7}
  let B := {g : G // ¬ orderOf g = 7}
  have hA (P : Sylow 7 G) (x : {g : P // g ≠ 1}) : orderOf ((x.val : P) : G) = 7 := by
    have hd := orderOf_dvd_natCard x.val
    change orderOf x.val ∣ Nat.card (P : Subgroup G) at hd
    rw [hcard P] at hd
    have hx := (Nat.prime_seven.dvd_iff_eq (fun he => x.property (orderOf_eq_one_iff.mp he))).mp hd
    exact (orderOf_injective P.1.subtype P.1.subtype_injective x.val).trans hx.symm
  let f : (Σ P : Sylow 7 G, {g : P // g ≠ 1}) → A :=
    fun x => ⟨x.2.val.val, hA x.1 x.2⟩
  have hf : Function.Injective f := by
    rintro ⟨P,x⟩ ⟨Q,y⟩ h
    have hg : (x.val.val : G) = y.val.val := congrArg Subtype.val h
    have hgp : Subgroup.zpowers x.val.val ≤ (P : Subgroup G) :=
      Subgroup.zpowers_le.mpr x.val.property
    have hgq : Subgroup.zpowers x.val.val ≤ (Q : Subgroup G) :=
      Subgroup.zpowers_le.mpr (hg.symm ▸ y.val.property)
    have hc : Nat.card (Subgroup.zpowers x.val.val) = 7 :=
      (Nat.card_zpowers _).trans (hA P x)
    have he : P = Q := Sylow.ext <|
      (Subgroup.eq_of_le_of_card_ge hgp (by rw [hc,hcard P])).symm.trans
        (Subgroup.eq_of_le_of_card_ge hgq (by rw [hc,hcard Q]))
    subst Q
    exact congrArg (Sigma.mk P) (Subtype.ext (Subtype.ext hg))
  let : Fintype (Sylow 7 G) := Fintype.ofFinite _
  have h48 : 48 ≤ Nat.card A := by
    have hc : Nat.card (Σ P : Sylow 7 G, {g : P // g ≠ 1}) = 48 := by
      rw [Nat.card_sigma]
      calc
        _ = ∑ _P : Sylow 7 G, (6 : ℕ) := by
          apply Finset.sum_congr rfl
          intro P _
          change Nat.card {g : (P : Subgroup G) // g ≠ 1} = 6
          rw [natCard_ne_one,hcard P]
        _ = 48 := by
          rw [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,hcount]
          norm_num [nsmul_eq_mul]
    exact hc ▸ Nat.card_le_card_of_injective f hf
  let : Fintype G := Fintype.ofFinite G
  have hB : Nat.card B ≤ 8 := by
    have he : Nat.card B = Nat.card G - Nat.card A := by
      simp only [A, B, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    omega
  have hSylow2 (Q : Sylow 2 G) : Nat.card Q = 8 :=
    two_sylow_card_of_fifty_six hG Q
  let j (Q : Sylow 2 G) : Q → B := fun x => ⟨x.val, fun he => by
    have hd := orderOf_dvd_natCard x
    change orderOf x ∣ Nat.card (Q : Subgroup G) at hd
    have ho : orderOf x = 7 :=
      (orderOf_injective Q.1.subtype Q.1.subtype_injective x).symm.trans he
    rw [ho,hSylow2 Q] at hd
    exact (by decide : ¬ 7 ∣ 8) hd⟩
  have hj (Q : Sylow 2 G) : Function.Injective (j Q) := fun _ _ h =>
    Subtype.ext (congrArg (fun y : B => y.val) h)
  have hsurj (Q : Sylow 2 G) : Function.Surjective (j Q) := by
    exact ((hj Q).bijective_of_nat_card_le (hSylow2 Q ▸ hB)).2
  have hle (P Q : Sylow 2 G) : (P : Subgroup G) ≤ (Q : Subgroup G) := by
    intro x hx
    obtain ⟨y,hy⟩ := hsurj Q (j P ⟨x,hx⟩)
    have hy' : (y.val : G) = x := congrArg Subtype.val hy
    exact hy' ▸ y.property
  exact ⟨fun P Q => Sylow.ext (le_antisymm (hle P Q) (hle Q P))⟩

private theorem card_eq_168_of_eight_sylow_seven {G X : Type*} [Group G] [Finite G]
    [MulAction G X] [FaithfulSMul G X] [IsPretransitive G X] [Fact (Nat.Prime 7)]
    (hX : Nat.card X = 7) (hG : Nat.card G ∣ 168)
    (hcount : Nat.card (Sylow 7 G) = 8) : Nat.card G = 168 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : 7 ∣ Nat.card G := seven_dvd_card_of_pretransitive (G := G) hX
  obtain ⟨P⟩ : Nonempty (Sylow 7 G) := inferInstance
  have hm := P.card_mul_index
  rw [seven_sylow_card hG hd P] at hm
  have hi : 8 ∣ P.index := hcount ▸ P.card_dvd_index
  have hcheck : ∀ n ∈ (24 : ℕ).divisors, 8 ∣ n → n = 8 ∨ n = 24 := by decide
  rcases hcheck _ (Nat.mem_divisors.mpr ⟨seven_sylow_index hG hd P,by decide⟩) hi with hi | hi
  · have h56 : Nat.card G = 56 := by omega
    let : Subsingleton (Sylow 2 G) := unique_sylow_two_of_order_fifty_six h56 hcount
    obtain ⟨Q⟩ : Nonempty (Sylow 2 G) := inferInstance
    let : (Q : Subgroup G).Normal := Q.normal_of_subsingleton
    have hc : Nat.card Q = 8 := two_sylow_card_of_fifty_six h56 Q
    have hne : (Q : Subgroup G) ≠ ⊥ := by
      intro h
      rw [h,Subgroup.card_bot] at hc
      omega
    have hbad := seven_dvd_card_of_normal hX (Q : Subgroup G) hne
    rw [hc] at hbad
    exact False.elim ((by decide : ¬ 7 ∣ 8) hbad)
  · omega

private theorem normal_card_seven_bound {G X : Type*} [Group G] [Finite G] [MulAction G X]
    [FaithfulSMul G X] (hX : Nat.card X = 7) (P : Subgroup G) [P.Normal]
    (hP : Nat.card P = 7) : Nat.card G ≤ 42 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : IsCyclic P := isCyclic_of_prime_card hP
  let : IsPretransitive P X := pretransitive_of_card_seven hP hX
  let : Finite X := Nat.finite_of_card_ne_zero (by omega)
  let : Nonempty X := (Nat.card_ne_zero.mp (by omega : Nat.card X ≠ 0)).1
  let x : X := Classical.choice inferInstance
  let f : G →* MulAut P := MulAut.conjNormal
  have he (g : f.ker) (p : P) : (g.val : G) * p.val = p.val * g.val := by
    have hg := MonoidHom.mem_ker.mp g.property
    have hh := congrArg (fun a : MulAut P => (a p).val) hg
    change g.val * p.val * g.val⁻¹ = p.val at hh
    exact eq_mul_of_mul_inv_eq hh
  let eval : f.ker → X := fun g => g.val • x
  have heval : Function.Injective eval := by
    intro g h hgh
    apply Subtype.ext
    apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
    intro y
    obtain ⟨p,hp⟩ := exists_smul_eq P x y
    change (p.val : G) • x = y at hp
    rw [← hp, ← mul_smul, he g p, mul_smul, show g.val • x = h.val • x from hgh,
      ← mul_smul, ← he h p, mul_smul]
  have hk := Nat.card_le_card_of_injective eval heval
  rw [hX] at hk
  have hr := Nat.card_le_card_of_injective f.range.subtype f.range.subtype_injective
  rw [IsCyclic.card_mulAut, hP, show Nat.totient 7 = 6 by decide] at hr
  rw [← Subgroup.card_ker_mul_card_range f]
  exact (Nat.mul_le_mul hk hr).trans_eq (by decide)

private theorem eight_sylow_seven_of_card_168 {G X : Type*} [Group G] [Finite G] [MulAction G X]
    [FaithfulSMul G X] [Fact (Nat.Prime 7)] (hX : Nat.card X = 7)
    (hG : Nat.card G = 168) : Nat.card (Sylow 7 G) = 8 := by
  have hd : 7 ∣ Nat.card G := hG ▸ (by decide : 7 ∣ 168)
  rcases seven_sylow_count (hG ▸ (dvd_rfl : 168 ∣ 168)) hd with h | h
  · let : Subsingleton (Sylow 7 G) := (Nat.card_eq_one_iff_unique.mp h).1
    obtain ⟨P⟩ : Nonempty (Sylow 7 G) := inferInstance
    let : (P : Subgroup G).Normal := P.normal_of_subsingleton
    have hc := normal_card_seven_bound hX (P : Subgroup G)
      (seven_sylow_card (hG ▸ (dvd_rfl : 168 ∣ 168)) hd P)
    omega
  · exact h

private theorem isSimple_of_eight_sylow_seven {G X : Type*} [Group G] [Finite G]
    [MulAction G X] [FaithfulSMul G X] [IsPretransitive G X] [Fact (Nat.Prime 7)]
    (hX : Nat.card X = 7) (hG : Nat.card G = 168) : IsSimpleGroup G := by
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨fun N _ => ?_⟩
  by_cases hN : N = ⊥
  · exact Or.inl hN
  · right
    have hd := seven_dvd_card_of_normal hX N hN
    have hNd : Nat.card N ∣ 168 := hG ▸ N.card_subgroup_dvd_card
    rcases seven_sylow_count hNd hd with hn | hn
    · let : Subsingleton (Sylow 7 N) := (Nat.card_eq_one_iff_unique.mp hn).1
      obtain ⟨P⟩ : Nonempty (Sylow 7 N) := inferInstance
      let Q := (P : Subgroup N).map N.subtype
      let : Q.Normal := inferInstance
      have hq : Nat.card Q = 7 := by
        rw [Subgroup.card_map_of_injective N.subtype_injective, seven_sylow_card hNd hd P]
      have hbad := normal_card_seven_bound hX Q hq
      omega
    · let : IsPretransitive N X := pretransitive_of_nontrivial_normal_on_seven hX N hN
      exact N.eq_top_of_card_eq ((card_eq_168_of_eight_sylow_seven hX hNd hn).trans hG.symm)

/-- A transitive subgroup of a faithful permutation group of degree seven and order
168 is either nonabelian simple or has a normal subgroup of order seven
and quotient of order dividing three. -/
theorem seven_point_group_dichotomy {G X : Type*} [Group G] [Finite G] [MulAction G X]
    [FaithfulSMul G X] (hX : Nat.card X = 7) (hG : Nat.card G = 168)
    (H : Subgroup G) [IsPretransitive H X] :
    (IsSimpleGroup H ∧ ¬ IsMulCommutative H) ∨
      ∃ P : Subgroup H, ∃ _ : P.Normal, Nat.card P = 7 ∧ Nat.card (H ⧸ P) ∣ 3 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hHd : Nat.card H ∣ 168 := hG ▸ H.card_subgroup_dvd_card
  have hd := seven_dvd_card_of_pretransitive (G := H) hX
  rcases seven_sylow_count hHd hd with hn | hn
  · right
    let : Subsingleton (Sylow 7 H) := (Nat.card_eq_one_iff_unique.mp hn).1
    obtain ⟨P⟩ : Nonempty (Sylow 7 H) := inferInstance
    have hP := seven_sylow_card hHd hd P
    let : (P : Subgroup H).Normal := P.normal_of_subsingleton
    let Q := (P : Subgroup H).map H.subtype
    have hc : Nat.card Q = 7 := by
      rw [Subgroup.card_map_of_injective H.subtype_injective, hP]
    have hp : IsPGroup 7 Q := IsPGroup.of_card (hc.trans (pow_one 7).symm)
    obtain ⟨S, hQS⟩ := hp.exists_le_sylow
    have hS := seven_sylow_card (hG ▸ (dvd_rfl : 168 ∣ 168))
      (hG ▸ (by decide : 7 ∣ 168)) S
    have hSQ : Q = (S : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge hQS (by rw [hc,hS])
    have hNorm : H ≤ Subgroup.normalizer (S : Set G) := by
      have h : H ≤ Subgroup.normalizer (Q : Set G) := by
        have h := (P : Subgroup H).le_normalizer_map H.subtype
        rwa [Subgroup.normalizer_eq_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h
      change H ≤ Subgroup.normalizer ((S : Subgroup G) : Set G)
      simpa only [hSQ] using h
    have hIndex := S.card_eq_index_normalizer
    rw [eight_sylow_seven_of_card_168 hX hG] at hIndex
    have hN := (Subgroup.normalizer (S : Set G)).card_mul_index
    rw [← hIndex] at hN
    have hNC : Nat.card (Subgroup.normalizer (S : Set G)) = 21 := by omega
    have hH21 := Subgroup.card_dvd_of_le hNorm
    rw [hNC] at hH21
    have hprod := (P : Subgroup H).card_eq_card_quotient_mul_card_subgroup
    rw [hP] at hprod
    refine ⟨P,inferInstance,hP,?_⟩
    exact Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 7)
      (show Nat.card (H ⧸ (P : Subgroup H)) * 7 ∣ 3 * 7 from hprod ▸ hH21)
  · left
    have hc := card_eq_168_of_eight_sylow_seven hX hHd hn
    let : IsSimpleGroup H := isSimple_of_eight_sylow_seven hX hc
    refine ⟨inferInstance,fun h => ?_⟩
    let : IsMulCommutative H := h
    have hp := Group.is_simple_iff_prime_card.mp (inferInstance : IsSimpleGroup H)
    rw [hc] at hp
    exact (by decide : (168 : ℕ) ≠ 2) ((hp.dvd_iff_eq (by decide : (2 : ℕ) ≠ 1)).mp
      (by decide : 2 ∣ 168))

/-- info: 'Erdos1162.seven_point_group_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms seven_point_group_dichotomy

end Erdos1162
