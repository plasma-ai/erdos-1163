module

public import Erdos1162.ElementaryEightSeedCheck

/-!
# Closed move menus cover all stable submodules

If a table of certified seed rows contains a row with zero seeds and every row's moves pass
`checkMoves`, then every XOR-stable submodule of `BitVec 3 → ℤ/2` equals the mask of some row whose
seeds lie in it (`row_of_closed_menu`). Consequently every such submodule is spanned by the
translates of three of its vectors (`seed_bound_of_closed_menu`).
-/

@[expose] public section

namespace Erdos1162.ElementaryEightModule

private theorem coverage_cases {n : ℕ} (rows : Fin n → SeedRow) (i : Fin n) (moves : List (Move n))
    (v : Word) (h : maskHas (moveCoverage rows i moves) v) :
    maskHas (rows i).mask v ∨ ∃ m ∈ moves, maskHas (translatedMask (rows i) m.representative) v := by
  induction moves with
  | nil => exact Or.inl h
  | cons m ms ih =>
    change maskHas (translatedMask (rows i) m.representative ||| moveCoverage rows i ms) v at h
    rcases (maskHas_or _ _ _).mp h with h | h
    · exact Or.inr ⟨m,List.mem_cons_self ..,h⟩
    · rcases ih h with h | ⟨a,ha,hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨a,List.mem_cons_of_mem _ ha,hv⟩

private theorem advance {n : ℕ} (rows : Fin n → CertifiedRow) (i : Fin n) (moves : List (Move n))
    (hc : checkMoves (fun j => (rows j).val) i moves = true)
    {M : Submodule K V} (hM : Stable M) (hseeds : ∀ k, decode ((rows i).val.seeds k) ∈ M)
    (v : Word) (hv : decode v ∈ M) :
    ∃ j, (∀ k, decode ((rows j).val.seeds k) ∈ M) ∧
      (∀ w, maskHas (rows i).val.mask w → maskHas (rows j).val.mask w) ∧ maskHas (rows j).val.mask v := by
  have hOld (w : Word) (hw : maskHas (rows i).val.mask w) : decode w ∈ M :=
    (seedSpan_le hM _ hseeds) ((rows i).val.check_sound (rows i).property hw)
  simp only [checkMoves,Bool.and_eq_true,beq_iff_eq] at hc
  have covered : maskHas (moveCoverage (fun j => (rows j).val) i moves) v := by
    rw [hc.2]
    change (BitVec.allOnes 256).getLsbD v.toNat = true
    rw [BitVec.getLsbD_allOnes]
    exact decide_eq_true v.isLt
  rcases coverage_cases _ i moves v covered with hOldv | ⟨m,hm,hAffine⟩
  · exact ⟨i,hseeds,fun _ hw => hw,hOldv⟩
  · have hcheck := List.all_eq_true.mp hc.1 m hm
    simp only [Move.check,Bool.and_eq_true,and_assoc] at hcheck
    refine ⟨m.target,?_,fun _ hw => maskLe_sound hcheck.1 hw, maskLe_sound hcheck.2.1 hAffine⟩
    rw [translatedMask,maskHas_pack] at hAffine
    obtain ⟨x,hx,hvx⟩ := List.mem_map.mp hAffine
    have hxOld : maskHas (rows i).val.mask x := by
      rw [← (rows i).val.check_words (rows i).property,maskHas_pack]
      exact hx
    have hRep : decode m.representative ∈ M := by
      have h : m.representative = v ^^^ x := by
        rw [← hvx,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
      rw [h,decode_xor]
      exact M.add_mem hv (hOld x hxOld)
    intro k
    have hm' := List.all_eq_true.mp hcheck.2.2 k (List.mem_finRange _)
    simp only [Bool.and_eq_true,beq_iff_eq] at hm'
    rw [← hm'.2,decode_xor]
    apply M.add_mem (hOld _ hm'.1)
    apply xorCombination_sound
    intro w hw
    obtain ⟨g,rfl⟩ := mem_orbit hw
    rw [decode_shift]
    exact hM g _ hRep

/-- A finite menu closed under the checked moves covers every stable submodule. -/
theorem row_of_closed_menu {n : ℕ} (rows : Fin n → CertifiedRow)
    (base : Fin n) (hbase : ∀ k, (rows base).val.seeds k = 0)
    (moves : Fin n → List (Move n))
    (hclosed : ∀ i, checkMoves (fun j => (rows j).val) i (moves i) = true)
    (M : Submodule K V) (hM : Stable M) :
    ∃ i, (∀ k, decode ((rows i).val.seeds k) ∈ M) ∧
      ∀ v : Word, maskHas (rows i).val.mask v ↔ decode v ∈ M := by
  classical
  have cover (vs : List Word) : ∃ i, (∀ k, decode ((rows i).val.seeds k) ∈ M) ∧
      ∀ v ∈ vs, decode v ∈ M → maskHas (rows i).val.mask v := by
    induction vs with
    | nil =>
      refine ⟨base,fun i => ?_,by simp⟩
      rw [hbase,decode_zero]
      exact M.zero_mem
    | cons v vs ih =>
      obtain ⟨i,hseeds,hi⟩ := ih
      by_cases hv : decode v ∈ M
      · obtain ⟨j,hj,hinc,hvj⟩ := advance rows i (moves i) (hclosed i) hM hseeds v hv
        refine ⟨j,hj,?_⟩
        intro x hx hxm
        rcases List.mem_cons.mp hx with rfl | hTail
        · exact hvj
        · exact hinc _ (hi x hTail hxm)
      · refine ⟨i,hseeds,?_⟩
        intro x hx hxm
        rcases List.mem_cons.mp hx with rfl | hTail
        · exact (hv hxm).elim
        · exact hi x hTail hxm
  let allWords : List Word := (List.finRange 256).map fun i => BitVec.ofNat 8 i.val
  obtain ⟨i,hseed,hi⟩ := cover allWords
  refine ⟨i,hseed,fun v => ?_⟩
  constructor
  · intro hv
    exact (seedSpan_le hM _ hseed) ((rows i).val.check_sound (rows i).property hv)
  · intro hv
    have hw : v ∈ allWords :=
      List.mem_map.mpr ⟨⟨v.toNat,v.isLt⟩,List.mem_finRange _,by simp⟩
    exact hi v hw hv

/-- Each certified row gives three translates-seeds. -/
theorem seed_bound_of_closed_menu {n : ℕ} (rows : Fin n → CertifiedRow)
    (base : Fin n) (hbase : ∀ k, (rows base).val.seeds k = 0)
    (moves : Fin n → List (Move n))
    (hclosed : ∀ i, checkMoves (fun j => (rows j).val) i (moves i) = true)
    (M : Submodule K V) (hM : Stable M) :
    ∃ a : Fin 3 → M, Submodule.span K
      (Set.range fun gi : BitVec 3 × Fin 3 => fun i => (a gi.2).val (gi.1 ^^^ i)) = M := by
  obtain ⟨i,hseed,hi⟩ := row_of_closed_menu rows base hbase moves hclosed M hM
  let a : Fin 3 → M := fun j => ⟨decode ((rows i).val.seeds j),hseed j⟩
  refine ⟨a,?_⟩
  change seedSpan (rows i).val.seeds = M
  apply le_antisymm (seedSpan_le hM _ hseed)
  intro v hv
  have hm := (hi (encode v)).mpr (by rwa [decode_encode])
  simpa only [decode_encode] using (rows i).val.check_sound (rows i).property hm

/-- info: 'Erdos1162.ElementaryEightModule.seed_bound_of_closed_menu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms seed_bound_of_closed_menu

end Erdos1162.ElementaryEightModule
