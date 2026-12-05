module

public import Erdos1162.BinaryExtraspecialStabilizers
public import Mathlib.LinearAlgebra.Pi

/-!
# Encoded spans and masks of eight-bit vectors

Defines `codedSpan`, the list of all subset sums of a list of eight-bit codes, the 256-bit masks
`maskOf` and `spanMask`, and `submoduleOfCodes L`, the submodule of `Fin 8 → ZMod 2` spanned by the
decoded codes. Basic lemmas characterize mask membership, transfer membership through linear maps
and compute `|submoduleOfCodes L|` from a duplicate-free coded span (`card_of_codedSpan`).
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.ExtraspecialBinaryModule

/-- Enumerate the binary span by taking all sums of subsets of the list. -/
def codedSpan : List (BitVec 8) → List (BitVec 8)
  | [] => [0]
  | a :: t => let s := codedSpan t; s ++ s.map (a ^^^ ·)

/-- Record a list of encoded vectors as a bit mask. -/
def maskOf : List (BitVec 8) → BitVec 256
  | [] => 0
  | a :: t => ((1 : BitVec 256) <<< a.toNat) ||| maskOf t

def spanMask (L : List (BitVec 8)) : BitVec 256 := maskOf (codedSpan L)

theorem inMask_ofList (a : BitVec 8) (L : List (BitVec 8)) :
    inMask (maskOf L) a = true ↔ a ∈ L := by
  induction L with
  | nil => simp [maskOf,inMask]
  | cons b t ih =>
    have ha : a.toNat < 256 := a.isLt
    have hb : b.toNat < 256 := b.isLt
    have hbit : (((1 : BitVec 256) <<< b.toNat).getLsbD a.toNat) = decide (a = b) := by
      rw [BitVec.getLsbD_shiftLeft]
      simp only [ha,decide_true]
      by_cases he : a = b
      · simp [he]
      · have hne : a.toNat ≠ b.toNat := fun h => he (BitVec.eq_of_toNat_eq h)
        by_cases hl : a.toNat < b.toNat
        · simp [hl,he]
        · have hp : a.toNat - b.toNat ≠ 0 := by omega
          simp [hl,hp,he]
    change ((((1 : BitVec 256) <<< b.toNat) ||| maskOf t).getLsbD a.toNat = true) ↔ _
    rw [BitVec.getLsbD_or,hbit,Bool.or_eq_true_iff]
    change (decide (a = b) = true ∨ inMask (maskOf t) a = true) ↔ _
    rw [decide_eq_true_eq,ih,List.mem_cons]

theorem inMask_span (a : BitVec 8) (L : List (BitVec 8)) :
    inMask (spanMask L) a = true ↔ a ∈ codedSpan L := inMask_ofList a _

theorem mask_transfer {m n : BitVec 256} (h : m ||| n = n)
    {a : BitVec 8} (ha : inMask m a = true) : inMask n a = true := by
  have he := congrArg (·.getLsbD a.toNat) h
  change m.getLsbD a.toNat = true at ha
  rw [BitVec.getLsbD_or,ha,Bool.true_or] at he
  exact he.symm

theorem zero_mem_codedSpan (L : List (BitVec 8)) : (0 : BitVec 8) ∈ codedSpan L := by
  induction L with
  | nil => simp [codedSpan]
  | cons a t ih => exact List.mem_append_left _ ih

theorem basis_mem_codedSpan {a : BitVec 8} {L : List (BitVec 8)}
    (ha : a ∈ L) : a ∈ codedSpan L := by
  induction L with
  | nil => simp at ha
  | cons b t ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨0,zero_mem_codedSpan _,by simp⟩
    · exact List.mem_append_left _ (ih h)

theorem linearMap_codedSpan_mem (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (T : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2)) (L : List (BitVec 8))
    (hL : ∀ a ∈ L, T (vector a) ∈ M) (a : BitVec 8) (ha : a ∈ codedSpan L) :
    T (vector a) ∈ M := by
  induction L generalizing a with
  | nil =>
    have h : a = 0 := by simpa [codedSpan] using ha
    rw [h,vector_zero,map_zero]
    exact M.zero_mem
  | cons b t ih =>
    have htail : ∀ a ∈ t, T (vector a) ∈ M := fun x hx => hL x (List.mem_cons_of_mem _ hx)
    rcases List.mem_append.mp ha with ha | ha
    · exact ih htail a ha
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      rw [vector_xor,map_add]
      exact M.add_mem (hL b List.mem_cons_self) (ih htail x hx)

theorem codedSpan_mem (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (L : List (BitVec 8)) (hL : ∀ a ∈ L, vector a ∈ M) (a : BitVec 8)
    (ha : a ∈ codedSpan L) : vector a ∈ M :=
  linearMap_codedSpan_mem M (LinearMap.id) L hL a ha

theorem card_of_codedSpan (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (L : List (BitVec 8)) (hL : (codedSpan L).Nodup)
    (hM : ∀ a : BitVec 8, vector a ∈ M ↔ a ∈ codedSpan L) :
    Nat.card M = (codedSpan L).length := by
  classical
  let e : {a : BitVec 8 // a ∈ codedSpan L} ≃ M :=
    Equiv.ofBijective (fun a => ⟨vector a.val,(hM _).mpr a.property⟩) (by
      constructor
      · intro a b h
        exact Subtype.ext (vector_injective (congrArg Subtype.val h))
      · intro v
        obtain ⟨a,ha⟩ := vector_surjective v.val
        exact ⟨⟨a,(hM _).mp (ha.symm ▸ v.property)⟩,Subtype.ext ha⟩)
  rw [← Nat.card_congr e]
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun _ => List.mem_toFinset.symm))]
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,List.toFinset_card_of_nodup hL]

private theorem xor_mem_codedSpan {a b : BitVec 8} {L : List (BitVec 8)}
    (ha : a ∈ codedSpan L) (hb : b ∈ codedSpan L) : a ^^^ b ∈ codedSpan L := by
  induction L generalizing a b with
  | nil =>
    have ha' : a = 0 := by simpa [codedSpan] using ha
    have hb' : b = 0 := by simpa [codedSpan] using hb
    subst a b
    simp [codedSpan]
  | cons c t ih =>
    rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
    · exact List.mem_append_left _ (ih ha hb)
    · obtain ⟨b,hb₀,rfl⟩ := List.mem_map.mp hb
      apply List.mem_append_right
      refine List.mem_map.mpr ⟨a ^^^ b,ih ha hb₀,?_⟩
      ac_rfl
    · obtain ⟨a,ha₀,rfl⟩ := List.mem_map.mp ha
      apply List.mem_append_right
      refine List.mem_map.mpr ⟨a ^^^ b,ih ha₀ hb,?_⟩
      ac_rfl
    · obtain ⟨a,ha₀,rfl⟩ := List.mem_map.mp ha
      obtain ⟨b,hb₀,rfl⟩ := List.mem_map.mp hb
      have he : (c ^^^ a) ^^^ (c ^^^ b) = a ^^^ b := by
        calc
          _ = (c ^^^ c) ^^^ (a ^^^ b) := by ac_rfl
          _ = _ := by simp
      exact List.mem_append_left _ (he.symm ▸ ih ha₀ hb₀)

/-- The actual submodule represented by a list of binary spanning vectors. -/
def submoduleOfCodes (L : List (BitVec 8)) : Submodule (ZMod 2) (Fin 8 → ZMod 2) where
  carrier := {v | ∃ a ∈ codedSpan L, vector a = v}
  zero_mem' := ⟨0,zero_mem_codedSpan L,vector_zero⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a ^^^ b,xor_mem_codedSpan ha hb,vector_xor a b⟩
  smul_mem' := by
    intro r v hv
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide +kernel) r with he | he
    · rw [he,zero_smul]
      exact ⟨0,zero_mem_codedSpan L,vector_zero⟩
    · rwa [he,one_smul]

theorem mem_submoduleOfCodes (L : List (BitVec 8)) (a : BitVec 8) :
    vector a ∈ submoduleOfCodes L ↔ a ∈ codedSpan L := by
  constructor
  · rintro ⟨b,hb,he⟩
    exact vector_injective he ▸ hb
  · intro ha
    exact ⟨a,ha,rfl⟩

end Erdos1162.ExtraspecialBinaryModule
