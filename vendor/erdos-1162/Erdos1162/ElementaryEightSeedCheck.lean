module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Bit-mask encoding of the regular eight-label module

Eight-bit words encode binary functions on `BitVec 3`, and 256-bit masks encode sets of words. A
checked `SeedRow` expresses its listed spanning vectors as sums of XOR translates of three seeds and
certifies that every word in its mask decodes into their span (`SeedRow.check_sound`). The test
`checkMoves` verifies that the row and its listed translates cover all words, that each target
contains the source and its indicated translate, and that the target seeds have the recorded
expressions.
-/

@[expose] public section

namespace Erdos1162.ElementaryEightModule

abbrev K := ZMod 2
abbrev V := BitVec 3 → K
abbrev Word := BitVec 8
abbrev Mask := BitVec 256

def bitScalar (b : Bool) : K := if b then 1 else 0

def mkWord (f : Fin 8 → Bool) : Word :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (by simp)

theorem mkWord_bit (f : Fin 8 → Bool) (i : ℕ) (hi : i < 8) :
    (mkWord f).getLsbD i = f ⟨i,hi⟩ := by
  have hh : i < (List.ofFn f).length := by simpa using hi
  simp only [mkWord,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hh,Option.getD_some,List.getElem_ofFn]

def decode (w : Word) : V := fun i => bitScalar (w.getLsbD i.toNat)

def encode (f : V) : Word := mkWord (fun i => decide (f (BitVec.ofNat 3 i.val) = 1))

theorem decode_encode (f : V) : decode (encode f) = f := by
  funext i
  have hscalar : ∀ x : K, bitScalar (decide (x = 1)) = x := by decide +kernel
  change bitScalar ((mkWord _).getLsbD i.toNat) = f i
  rw [mkWord_bit _ i.toNat i.isLt]
  simpa using hscalar (f i)

@[simp] theorem decode_zero : decode 0 = 0 := by
  funext i
  simp [decode,bitScalar]

theorem decode_xor (u v : Word) : decode (u ^^^ v) = decode u + decode v := by
  have hscalar : ∀ a b : Bool, bitScalar (Bool.xor a b) = bitScalar a + bitScalar b := by decide +kernel
  funext i
  simp only [decode,BitVec.getLsbD_xor,Pi.add_apply]
  exact hscalar _ _

def shift (g : BitVec 3) (w : Word) : Word :=
  mkWord (fun i => w.getLsbD ((g ^^^ BitVec.ofNat 3 i.val).toNat))

theorem decode_shift (g : BitVec 3) (w : Word) : decode (shift g w) = fun i => decode w (g ^^^ i) := by
  funext i
  unfold decode shift
  rw [mkWord_bit _ i.toNat i.isLt]
  simp

def maskHas (m : Mask) (v : Word) : Bool := m.getLsbD v.toNat

def singletonMask (v : Word) : Mask := BitVec.twoPow 256 v.toNat

theorem maskHas_singleton (v w : Word) : maskHas (singletonMask v) w ↔ v = w := by
  have h := v.isLt
  simp only [maskHas,singletonMask,BitVec.getLsbD_twoPow,Bool.and_eq_true,decide_eq_true_eq,h,true_and]
  exact ⟨BitVec.eq_of_toNat_eq,congrArg BitVec.toNat⟩

theorem maskHas_or (m n : Mask) (v : Word) : maskHas (m ||| n) v ↔ maskHas m v ∨ maskHas n v := by
  simp [maskHas,Bool.or_eq_true]

def maskLe (m n : Mask) : Bool := (m &&& n) == m

theorem maskLe_sound {m n : Mask} {v : Word} (h : maskLe m n = true) (hm : maskHas m v) : maskHas n v := by
  have hx := congrArg (fun t : Mask => t.getLsbD v.toNat) (beq_iff_eq.mp h : m &&& n = m)
  have hm' : m.getLsbD v.toNat = true := hm
  change n.getLsbD v.toNat = true
  simpa [hm',BitVec.getLsbD_and] using hx

def pack : List Word → Mask :=
  List.foldr (fun v m => singletonMask v ||| m) 0

theorem maskHas_pack (vs : List Word) (v : Word) : maskHas (pack vs) v ↔ v ∈ vs := by
  induction vs with
  | nil => simp [pack,maskHas]
  | cons w ws ih =>
    change maskHas (singletonMask w ||| pack ws) v ↔ _
    rw [maskHas_or,maskHas_singleton,ih,List.mem_cons,eq_comm (a := w)]

def xorSums : List Word → List Word
  | [] => [0]
  | v :: rest => xorSums rest ++ (xorSums rest).map (v ^^^ ·)

theorem xorSums_sound (M : Submodule K V) {vs : List Word}
    (h : ∀ w ∈ vs, decode w ∈ M) : ∀ w ∈ xorSums vs, decode w ∈ M := by
  induction vs with
  | nil =>
    intro w hw
    have h0 : w = 0 := by simpa [xorSums] using hw
    rw [h0,decode_zero]
    exact M.zero_mem
  | cons v rest ih =>
    have hr := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    intro w hw
    simp only [xorSums,List.mem_append,List.mem_map] at hw
    rcases hw with hw | ⟨a,ha,rfl⟩
    · exact hr w hw
    · rw [decode_xor]
      exact M.add_mem (h v (List.mem_cons_self ..)) (hr a ha)

def xorCombination : List Word → ℕ → Word
  | [], _ => 0
  | w :: ws, c => (if c.testBit 0 then w else 0) ^^^ xorCombination ws (c / 2)

theorem xorCombination_sound (M : Submodule K V) {ws : List Word}
    (h : ∀ w ∈ ws, decode w ∈ M) (c : ℕ) : decode (xorCombination ws c) ∈ M := by
  induction ws generalizing c with
  | nil =>
    change decode (0 : Word) ∈ M
    rw [decode_zero]
    exact M.zero_mem
  | cons v rest ih =>
    rw [xorCombination,decode_xor]
    apply M.add_mem
    · split
      · exact h _ (List.mem_cons_self ..)
      · rw [decode_zero]
        exact M.zero_mem
    · exact ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) _

def translates (seeds : Fin 3 → Word) : List Word :=
  (List.finRange 8).flatMap fun g => (List.finRange 3).map fun i => shift (BitVec.ofNat 3 g.val) (seeds i)

theorem mem_translates {seeds : Fin 3 → Word} {w : Word} (h : w ∈ translates seeds) :
    ∃ g : BitVec 3, ∃ i : Fin 3, w = shift g (seeds i) := by
  obtain ⟨g,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact ⟨_,i,rfl⟩

def orbit (w : Word) : List Word :=
  (List.finRange 8).map fun g => shift (BitVec.ofNat 3 g.val) w

theorem mem_orbit {w v : Word} (h : v ∈ orbit w) : ∃ g : BitVec 3, v = shift g w := by
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp h
  exact ⟨_,rfl⟩

def Stable (M : Submodule K V) : Prop := ∀ (g : BitVec 3) (v : V), v ∈ M → (fun i => v (g ^^^ i)) ∈ M

def seedSpan (seeds : Fin 3 → Word) : Submodule K V :=
  Submodule.span K (Set.range fun gi : BitVec 3 × Fin 3 => fun i => (decode (seeds gi.2)) (gi.1 ^^^ i))

theorem seedSpan_le {M : Submodule K V} (hM : Stable M) (seeds : Fin 3 → Word)
    (h : ∀ i, decode (seeds i) ∈ M) : seedSpan seeds ≤ M := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨g,i⟩,rfl⟩
  exact hM g _ (h i)

structure SeedRow where
  mask : Mask
  seeds : Fin 3 → Word
  basis : List (Word × ℕ)

def SeedRow.words (r : SeedRow) : List Word := xorSums (r.basis.map Prod.fst)

def SeedRow.check (r : SeedRow) : Bool :=
  r.basis.all (fun p => xorCombination (translates r.seeds) p.2 == p.1) && (pack r.words == r.mask)

theorem SeedRow.check_words (r : SeedRow) (h : r.check = true) : pack r.words = r.mask := by
  simp only [SeedRow.check,Bool.and_eq_true,beq_iff_eq] at h
  exact h.2

theorem SeedRow.check_sound (r : SeedRow) (hr : r.check = true) {w : Word}
    (hw : maskHas r.mask w) : decode w ∈ seedSpan r.seeds := by
  rw [← r.check_words hr,maskHas_pack] at hw
  apply xorSums_sound _ _ w hw
  intro v hv
  obtain ⟨⟨a,c⟩,hdata,rfl⟩ := List.mem_map.mp hv
  simp only [SeedRow.check,Bool.and_eq_true] at hr
  have he : xorCombination (translates r.seeds) c = a := beq_iff_eq.mp (List.all_eq_true.mp hr.1 _ hdata)
  rw [← he]
  apply xorCombination_sound
  intro u hu
  obtain ⟨g,i,rfl⟩ := mem_translates hu
  rw [decode_shift]
  exact Submodule.subset_span (Set.mem_range_self (g,i))

abbrev CertifiedRow := {r : SeedRow // r.check = true}

structure Move (n : ℕ) where
  representative : Word
  target : Fin n
  supports : Fin 3 → (Word × ℕ)

def translatedMask (r : SeedRow) (v : Word) : Mask := pack (r.words.map (v ^^^ ·))

def Move.check {n : ℕ} (rows : Fin n → SeedRow) (i : Fin n) (m : Move n) : Bool :=
  let src := rows i
  let tgt := rows m.target
  maskLe src.mask tgt.mask && maskLe (translatedMask src m.representative) tgt.mask &&
  (List.finRange 3).all (fun j =>
    maskHas src.mask (m.supports j).1 &&
    (((m.supports j).1 ^^^ xorCombination (orbit m.representative) (m.supports j).2) == tgt.seeds j))

def moveCoverage {n : ℕ} (rows : Fin n → SeedRow) (i : Fin n) (moves : List (Move n)) : Mask :=
  moves.foldr (fun m s => translatedMask (rows i) m.representative ||| s) (rows i).mask

def checkMoves {n : ℕ} (rows : Fin n → SeedRow) (i : Fin n) (moves : List (Move n)) : Bool :=
  moves.all (fun m => m.check rows i) && (moveCoverage rows i moves == BitVec.allOnes 256)

end Erdos1162.ElementaryEightModule
