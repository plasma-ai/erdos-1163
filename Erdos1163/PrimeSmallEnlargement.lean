module

public import Erdos1163.LargePrimeSylow
public import Erdos1163.RestrictedLargePrimeSupport
import Erdos1163.PrimeOrderLabelLift

/-!
# Small supported enlargements of prime-order elements

If `g` has prime order `p` in a primitive group and fixes between `1` and `p - 1` points, there are
a subgroup `H` containing `⟨g⟩` and a set `s` such that `H` fixes every point outside `s`, `s` adds
at most one point per nontrivial cycle to the support of `g`, and some element of `H` moves an added
point into the support of `g` (`exists_prime_small_enlargement`).
-/

@[expose] public section

open Equiv MulAction
open scoped Pointwise

namespace Erdos1163

/-- An order-`p` element of a primitive group that fixes between one and
`p - 1` points has a supported enlargement joining a fixed point to a moved
point. The enlargement adds at most one point per nontrivial cycle. -/
theorem exists_prime_small_enlargement {X : Type*} [Fintype X] [DecidableEq X]
    {G : Subgroup (Perm X)} (hG : IsPreprimitive G X) {p : ℕ} (hp : p.Prime)
    (g : G) (hg : orderOf g = p) (hfixpos : 0 < (g : Perm X).supportᶜ.card)
    (hfixlt : (g : Perm X).supportᶜ.card < p) :
    ∃ (H : Subgroup G) (s : Finset X), Subgroup.zpowers g ≤ H ∧
      (∀ t : H, ∀ x ∉ s, (t.val : Perm X) x = x) ∧
      (s \ (g : Perm X).support).card ≤ (g : Perm X).cycleType.card ∧
      ∃ a y : X, a ∈ s \ (g : Perm X).support ∧ y ∈ (g : Perm X).support ∧
        ∃ t : H, t • a = y := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let S := (g : Perm X).support
  have hgorder : orderOf (g : Perm X) = p := (Subgroup.orderOf_coe g).trans hg
  have hgpow : (g : Perm X) ^ p = 1 := hgorder ▸ pow_orderOf_eq_one _
  have hgne : g ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hg
    exact hp.ne_one hg.symm
  have hS : (S : Set X).Nonempty := by
    rw [Finset.coe_nonempty, Finset.nonempty_iff_ne_empty]
    exact fun h => hgne (Subtype.ext (Perm.support_eq_empty_iff.mp h))
  have hSproper : (S : Set X) ≠ Set.univ := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hfixpos
    intro h
    apply Finset.mem_compl.mp hx
    change x ∈ (S : Set X)
    rw [h]
    exact Set.mem_univ _
  obtain ⟨c, x, hx, hcx⟩ := exists_conjugate_moves_outside hG hgne hS hSproper
  let h := c * g * c⁻¹
  have hh : orderOf h = p := by
    have hsem : SemiconjBy c g h := by simp [SemiconjBy, h, mul_assoc]
    exact (SemiconjBy.orderOf_eq c hsem).symm.trans hg
  let P (n : ℕ) : Prop := ∃ a : G, orderOf a = p ∧
    ((a : Perm X).support \ S).Nonempty ∧ ((a : Perm X).support \ S).card = n
  have hP : ∃ n, P n := by
    refine ⟨_, h, hh, ⟨h • x, Finset.mem_sdiff.mpr ⟨Perm.mem_support.mpr ?_, hcx⟩⟩, rfl⟩
    intro hfix
    change h.val (h.val x) = h.val x at hfix
    apply hcx
    change h.val x ∈ (S : Set X)
    rwa [h.val.injective hfix]
  obtain ⟨a, ha, hnew, hcard⟩ := Nat.find_spec hP
  let T := S ∪ (a : Perm X).support
  let D := T \ S
  let K := G ⊓ fixingSubgroup (Perm X) (T : Set X)ᶜ
  let H := K.subgroupOf G
  have hST : S ⊆ T := Finset.subset_union_left
  have hfix (k : K) (x : X) (hx : x ∉ T) : k.val x = x :=
    (mem_fixingSubgroup_iff (Perm X)).mp k.property.2 x hx
  have hmem {b : Perm X} (hb : b ∈ G) (hs : b.support ⊆ T) : b ∈ K :=
    ⟨hb, (mem_fixingSubgroup_iff (Perm X)).mpr fun x hx => Perm.notMem_support.mp (fun h => hx (hs h))⟩
  have haK : (a : Perm X) ∈ K := hmem a.property Finset.subset_union_right
  let aK : K := ⟨a.val, haK⟩
  have haKorder : orderOf aK = p :=
    (Subgroup.orderOf_coe aK).symm.trans ((Subgroup.orderOf_coe a).trans ha)
  have hTmap (k : K) : T.map k.val.toEmbedding = T := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_map])
    rintro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
    by_contra hnot
    change k.val w ∉ T at hnot
    apply hnot
    rwa [k.val.injective (hfix k (k.val w) hnot)]
  have hD : D = (a : Perm X).support \ S := by
    ext z
    simp only [D, T, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hDmem : D.Nonempty := hD.symm ▸ hnew
  have hDlt : D.card < p := by
    exact (Finset.card_le_card (fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2)).trans_lt hfixlt
  let A : Set (Perm X) := {b | b ∈ G ∧ orderOf b = p}
  have hblock : IsBlock K (D : Set X) := by
    apply isBlock_fresh_support_of_minimal_extension (A := A) hST hTmap
    · intro k b hb
      have hsem : SemiconjBy k.val b (k.val * b * k.val⁻¹) := by simp [SemiconjBy, mul_assoc]
      exact ⟨G.mul_mem (G.mul_mem k.property.1 hb.1) (G.inv_mem k.property.1),
        (SemiconjBy.orderOf_eq k.val hsem).symm.trans hb.2⟩
    · intro z hz
      exact ⟨g.val, ⟨g.property, hgorder⟩, le_rfl, hz⟩
    · intro b hb hnewb
      change D.card ≤ (b.support \ S).card
      rw [hD, hcard]
      let b' : G := ⟨b, hb.1⟩
      have hb' : orderOf b' = p := (Subgroup.orderOf_coe b').symm.trans hb.2
      exact Nat.find_min' hP (show P _ from ⟨b', hb', hnewb, rfl⟩)
  have hmove : aK • (D : Set X) ≠ (D : Set X) := by
    intro hstab
    let L := stabilizer K (D : Set X)
    let V : SubMulAction L X :=
      { carrier := D
        smul_mem' := by
          intro k z hz
          exact (mem_stabilizer_set' (D : Set X).toFinite).mp k.property hz }
    let aL : L := ⟨aK, mem_stabilizer_iff.mpr hstab⟩
    have haL : orderOf aL = p := (Subgroup.orderOf_coe aL).symm.trans haKorder
    have hV : Nat.card V < p := by
      change Nat.card (D : Set X) < p
      rwa [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    obtain ⟨z, hz⟩ := hDmem
    let z' : V := ⟨z, hz⟩
    let f : L →* Perm Unit := 1
    let label : V → Unit := fun _ => ()
    have hfibre : Nat.card {w : V // label w = label z'} < p :=
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_lt hV
    have hfixed : aL • z' = z' := smul_eq_self_of_fixed_label_of_card_lt f label
      (fun _ _ => Subsingleton.elim _ _) (x := z') hp hfibre haL (Subsingleton.elim _ _)
    exact Perm.mem_support.mp ((Finset.mem_sdiff.mp (hD ▸ hz)).1) (congrArg Subtype.val hfixed)
  have hDsize : D.card ≤ (g : Perm X).cycleType.card := by
    have haPow : (a : Perm X) ^ p = 1 :=
      ((Subgroup.orderOf_coe a).trans ha) ▸ pow_orderOf_eq_one _
    have haCard := support_card_eq_prime_mul_cycle_count a.val haPow
    have haBound : (a : Perm X).support.card ≤ S.card := by
      rw [haCard, support_card_eq_prime_mul_div_of_fixed_lt hp g.val hgpow hfixlt]
      apply Nat.mul_le_mul_left
      apply (Nat.le_div_iff_mul_le hp.pos).mpr
      rw [mul_comm, ← haCard, Nat.card_eq_fintype_card]
      exact Finset.card_le_univ _
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    calc
      p * D.card ≤ (a : Perm X).support.card := by
        simpa only [haKorder] using orderOf_mul_card_le_support_of_block_moved hblock
          (haKorder.symm ▸ hp) hmove
      _ ≤ S.card := haBound
      _ = p * (g : Perm X).cycleType.card := support_card_eq_prime_mul_cycle_count g.val hgpow
  have hleave : ∃ x ∈ D, a.val x ∉ D := by
    by_contra! h
    apply hmove
    apply mem_stabilizer_iff.mp
    apply (mem_stabilizer_set_iff_smul_set_subset (D : Set X).toFinite).mpr
    rintro _ ⟨z, hz, rfl⟩
    exact h z hz
  obtain ⟨z, hz, hza⟩ := hleave
  have hyaT : a.val z ∈ T := by
    rw [← hTmap aK]
    exact Finset.mem_map.mpr ⟨z, (Finset.mem_sdiff.mp hz).1, rfl⟩
  have hyaS : a.val z ∈ S := by
    by_contra hnot
    exact hza (Finset.mem_sdiff.mpr ⟨hyaT, hnot⟩)
  exact ⟨H, T, Subgroup.zpowers_le.mpr (hmem g.property hST),
    fun t x hx => hfix ⟨t.val.val, t.property⟩ x hx,
    hDsize, z, a.val z, hz, hyaS, ⟨a, haK⟩, rfl⟩

end Erdos1163
