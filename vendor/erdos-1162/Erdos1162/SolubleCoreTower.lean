module

public import Erdos1162.PerfectProductRank
public import Erdos1162.SolubleCoreExtension

/-!
# Soluble cores along a tower of quotients

Suppose a finite group `A ≅ X 0` has a tower of `B` levels ending in the trivial group `X B`. At
each level `d < B`, the surjection `X d → Y d` has abelian kernel and the surjection `Y d → X (d+1)`
has kernel of rank at most `p`. Then a soluble subgroup together with at most `B * p` elements
generates `A` (`exists_soluble_core_of_bounded_tower`).
-/

public section

namespace Erdos1162

/-- Across each level an abelian kernel costs no generators and the other
kernel costs at most its rank. The terminal image contributes no generators. -/
theorem exists_soluble_core_of_bounded_tower {A : Type*} [Group A] [Finite A]
    (X Y : ℕ → Type*) [∀ d, Group (X d)] [∀ d, Group (Y d)] [∀ d, Finite (Y d)]
    (a : ∀ d, X d →* Y d) (s : ∀ d, Y d →* X (d+1))
    (e : A ≃* X 0) (B p : ℕ) (htop : Subsingleton (X B))
    (ha : ∀ d < B, Function.Surjective (a d)) (hs : ∀ d < B, Function.Surjective (s d))
    (hab : ∀ d < B, IsMulCommutative (a d).ker)
    (hr : ∀ d < B, Group.rank (s d).ker ≤ p) :
    ∃ (K : Subgroup A) (S : Finset A), Group.IsSolvable K ∧ S.card ≤ B*p ∧
      Subgroup.closure ((S : Set A) ∪ K) = ⊤ := by
  classical
  have gen (k : ℕ) (hk : k ≤ B) :
      ∃ (K : Subgroup (X (B-k))) (S : Finset (X (B-k))), Group.IsSolvable K ∧ S.card ≤ k*p ∧
        Subgroup.closure ((S : Set (X (B-k))) ∪ K) = ⊤ := by
    induction k with
    | zero =>
      rw [Nat.sub_zero]
      let : Subsingleton (X B) := htop
      refine ⟨⊥,∅,inferInstance,by simp,?_⟩
      apply top_unique
      intro x _
      rw [Subsingleton.elim x 1]
      exact Subgroup.one_mem _
    | succ k ih =>
      let d := B-(k+1)
      have hd : B-k = d+1 := by dsimp [d]; omega
      have hdB : d < B := by dsimp [d]; omega
      have h := ih (by omega)
      rw [hd] at h
      obtain ⟨K,S,hK,hS,hgen⟩ := h
      let : Group.IsSolvable K := hK
      obtain ⟨L,T,hL,hT,hLT⟩ :=
        soluble_core_extension_of_kernel_rank (s d) (hs d hdB) K S hgen
      let : Group.IsSolvable L := hL
      let : IsMulCommutative (a d).ker := hab d hdB
      obtain ⟨M,V,hM,hV,hMV⟩ :=
        soluble_core_extension_of_commutative_kernel (a d) (ha d hdB) L T hLT
      exact ⟨M,V,hM,hV.trans (hT.trans ((Nat.add_le_add hS (hr d hdB)).trans_eq
        (Nat.succ_mul k p).symm)),hMV⟩
  have h := gen B le_rfl
  rw [Nat.sub_self] at h
  obtain ⟨K,S,hK,hS,hgen⟩ := h
  let : Group.IsSolvable K := hK
  have hker : e.toMonoidHom.ker = ⊥ := e.toMonoidHom.ker_eq_bot_iff.mpr e.injective
  let : IsMulCommutative e.toMonoidHom.ker := by
    rw [hker]
    exact IsMulCommutative.of_comm (fun _ _ => Subsingleton.elim _ _)
  obtain ⟨M,T,hM,hT,hMT⟩ :=
    soluble_core_extension_of_commutative_kernel e.toMonoidHom e.surjective K S hgen
  exact ⟨M,T,hM,hT.trans hS,hMT⟩

end Erdos1162

/-- info: 'Erdos1162.exists_soluble_core_of_bounded_tower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.exists_soluble_core_of_bounded_tower
