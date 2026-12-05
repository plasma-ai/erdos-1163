module

public import Erdos1162.ElementaryEightSaturation
public import Mathlib.Data.BitVec
import Mathlib.Tactic

/-!
# Center capacity of row 45 on eight labels

For submodules `B,L` of `BitVec 3 → ℤ/2`, `centerActors B L` consists of the XOR translations acting
trivially on `B` modulo `L`, and `centerFixed B L` consists of the vectors of `B` fixed modulo `L`
by all translations. If `B` matches row 45 and `|B| = 8 |augmentation B|`, its augmentation matches
row 27. Every XOR-stable `L` properly contained in this augmentation satisfies
`|centerActors B L| |centerFixed B L| ≤ 8 |L|` (`regular_row45_center_capacity`).
-/

@[expose] public section

namespace Erdos1162.ElementaryEightModule

local instance centerCapacityFintypeBitVec (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2 ^ n)) BitVec.equivFin.toEquiv.symm

/-- Translations acting trivially on the kernel modulo the denominator. -/
def centerActors (B L : Submodule K V) : Set (BitVec 3) :=
  {a | ∀ v ∈ B, (fun x => v (a ^^^ x) + v x) ∈ L}

/-- Kernel vectors fixed modulo the denominator by all translations. -/
def centerFixed (B L : Submodule K V) : Set V :=
  {v | v ∈ B ∧ ∀ a : BitVec 3, (fun x => v (a ^^^ x) + v x) ∈ L}

def actorFinset (m l : Mask) : Finset (BitVec 3) :=
  Finset.univ.filter fun a => ∀ w ∈ maskFinset m, maskHas l (displacement a w)

def fixedFinset (m l : Mask) : Finset Word :=
  (maskFinset m).filter fun w => ∀ a : BitVec 3, maskHas l (displacement a w)

theorem actor_card_eq {m l : Mask} {B L : Submodule K V}
    (hB : ∀ w, maskHas m w ↔ decode w ∈ B) (hL : ∀ w, maskHas l w ↔ decode w ∈ L) :
    (actorFinset m l).card = Nat.card (centerActors B L) := by
  have hset : (↑(actorFinset m l) : Set (BitVec 3)) = centerActors B L := by
    ext a
    simp only [Finset.mem_coe,actorFinset,Finset.mem_filter,Finset.mem_univ,true_and,
      mem_maskFinset,hB,hL,decode_displacement,centerActors,Set.mem_ofPred_eq]
    constructor
    · intro ha v hv
      simpa only [decode_encode] using ha (encode v) (by simpa only [decode_encode] using hv)
    · exact fun ha w hw => ha (decode w) hw
  rw [← hset]
  change (actorFinset m l).card = Nat.card ↥(actorFinset m l)
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]

theorem fixed_card_eq {m l : Mask} {B L : Submodule K V}
    (hB : ∀ w, maskHas m w ↔ decode w ∈ B) (hL : ∀ w, maskHas l w ↔ decode w ∈ L) :
    (fixedFinset m l).card = Nat.card (centerFixed B L) := by
  have hmatch (w : Word) : w ∈ fixedFinset m l ↔ decode w ∈ centerFixed B L := by
    simp only [fixedFinset,Finset.mem_filter,mem_maskFinset,hB,hL,decode_displacement,
      centerFixed,Set.mem_ofPred_eq]
  let f : ↥(fixedFinset m l) → centerFixed B L := fun w => ⟨decode w.val,(hmatch _).mp w.property⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => Subtype.ext (decode_injective (congrArg Subtype.val h)),?_⟩
    intro v
    refine ⟨⟨encode v.val,(hmatch _).mpr ?_⟩,Subtype.ext (decode_encode _)⟩
    simpa only [decode_encode] using v.property
  rw [← Nat.card_eq_of_bijective f hf,Nat.card_eq_fintype_card,Fintype.card_coe]

private theorem maskLe_complete {m n : Mask} (h : ∀ w, maskHas m w → maskHas n w) :
    maskLe m n = true := by
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let w := BitVec.ofNat 8 i
  have hw : w.toNat = i := by simp [w,Nat.mod_eq_of_lt hi]
  rw [← hw,BitVec.getLsbD_and]
  change (maskHas m w && maskHas n w) = maskHas m w
  by_cases hm : maskHas m w
  · simp [hm,h _ hm]
  · simp [hm]

theorem regular_row27_mask_card : (maskFinset (regularRows 27).mask).card = 16 := by decide +kernel

theorem regular_row45_mask_card : (maskFinset (regularRows 45).mask).card = 128 := by decide +kernel

private def row45Displacements : List (BitVec 3 × Word) := [(1,5),(1,17),(2,17),(1,85)]

private theorem row45Displacements_checked :
    row45Displacements.all (fun q => maskHas (regularRows 45).mask q.2) = true ∧
    lowerAugMask row45Displacements = (regularRows 27).mask := by
  decide +kernel

/-- The rank-three head on row 45 identifies its augmentation with row 27. -/
theorem regular_row45_augmentation_matches_row27 {B : Submodule K V}
    (hB : ∀ w, maskHas (regularRows 45).mask w ↔ decode w ∈ B)
    (hhead : Nat.card B = 8 * Nat.card (augmentation B)) :
    ∀ w, maskHas (regularRows 27).mask w ↔ decode w ∈ augmentation B := by
  have hlower (w : Word) (hw : maskHas (regularRows 27).mask w) : decode w ∈ augmentation B := by
    rw [← row45Displacements_checked.2,lowerAugMask,maskHas_pack] at hw
    apply xorSums_sound _ _ w hw
    intro u hu
    obtain ⟨⟨a,v⟩,hv,rfl⟩ := List.mem_map.mp hu
    have hvB := (hB _).mp (List.all_eq_true.mp row45Displacements_checked.1 (a,v) hv)
    rw [decode_displacement]
    exact Submodule.subset_span (Set.mem_range_self (a,(⟨decode v,hvB⟩ : B)))
  let S := maskFinset (regularRows 27).mask
  let f : S → augmentation B := fun w => ⟨decode w.val,hlower _ (mem_maskFinset _ _ |>.mp w.property)⟩
  have hcard : Nat.card (augmentation B) ≤ Nat.card S := by
    have hc := card_mask_matches hB
    rw [regular_row45_mask_card] at hc
    rw [Nat.card_eq_fintype_card (α := ↥S),Fintype.card_coe]
    change Nat.card (augmentation B) ≤ (maskFinset (regularRows 27).mask).card
    rw [regular_row27_mask_card]
    omega
  let : Finite V := Finite.of_injective encode (Function.LeftInverse.injective decode_encode)
  have hfinj : Function.Injective f :=
    fun a b hab => Subtype.ext (decode_injective (congrArg Subtype.val hab))
  have hfsurj := (hfinj.bijective_of_nat_card_le hcard).2
  intro w
  refine ⟨hlower w,?_⟩
  intro hw
  obtain ⟨u,hu⟩ := hfsurj ⟨decode w,hw⟩
  have hw' : u.val = w := decode_injective (congrArg Subtype.val hu)
  exact hw' ▸ (mem_maskFinset _ _ |>.mp u.property)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem proper_row27_capacity_checked : ∀ i : Fin 47,
    maskLe (regularRows i).mask (regularRows 27).mask = true →
    (regularRows i).mask ≠ (regularRows 27).mask →
    (actorFinset (regularRows 45).mask (regularRows i).mask).card *
      (fixedFinset (regularRows 45).mask (regularRows i).mask).card ≤
        8 * (maskFinset (regularRows i).mask).card := by
  decide +kernel

/-- The proper stable denominators in the augmentation bound the center capacity
of the regular rank-six kernel. -/
theorem regular_row45_center_capacity {B L : Submodule K V}
    (hB : ∀ w, maskHas (regularRows 45).mask w ↔ decode w ∈ B)
    (hhead : Nat.card B = 8 * Nat.card (augmentation B))
    (hL : Stable L) (hLA : L ≤ augmentation B) (hproper : L ≠ augmentation B) :
    Nat.card (centerActors B L) * Nat.card (centerFixed B L) ≤ 8 * Nat.card L := by
  obtain ⟨i,hi⟩ := regular_submodule_row L hL
  have hAug := regular_row45_augmentation_matches_row27 hB hhead
  have hmask := maskLe_complete (fun w hw => (hAug w).mpr (hLA ((hi w).mp hw)))
  have hne : (regularRows i).mask ≠ (regularRows 27).mask := by
    intro he
    apply hproper
    ext v
    have h := (hi (encode v)).symm.trans (he.symm ▸ hAug (encode v))
    simpa only [decode_encode] using h
  have hc := proper_row27_capacity_checked i hmask hne
  rwa [actor_card_eq hB hi,fixed_card_eq hB hi,card_mask_matches hi] at hc

/-- info: 'Erdos1162.ElementaryEightModule.regular_row45_center_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms regular_row45_center_capacity

end Erdos1162.ElementaryEightModule
