module

public import Erdos1162.BinaryAbelianizationKernelBound
public import Erdos1162.NormalGenerationGapAbelianization
import Mathlib.Tactic

/-!
# Abelianization orders and the retained top quotient

A surjection whose kernel lies in the derived subgroup preserves the order of the abelianization.
For a surjection `f : G → H` of finite groups with abelianizations of orders `2^(d+r)` and `2^r`,
respectively, `binary_derived_card_mul_pow_of_abelianization` gives
`2^d · |[G,G]| = |ker f| · |[H,H]|`. When `N` is normal in `G` and `β(N)` is normal in `H`,
`binaryRetainedTopMap` induces `G ⧸ N → H ⧸ β(N)`, with formulas for its kernel and the image of the
source center.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

variable {G H : Type} [Group G] [Group H]

/-- An onto map with derived kernel preserves the abelianization. -/
theorem abelianization_card_eq_of_surjective_ker_le_commutator (f : G →* H)
    (hf : Function.Surjective f) (hker : f.ker ≤ commutator G) :
    Nat.card (Abelianization H) = Nat.card (Abelianization G) := by
  let af := Abelianization.map f
  have ha : Function.Surjective af := by
    intro x
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (commutator H) x
    obtain ⟨g,rfl⟩ := hf y
    exact ⟨Abelianization.of g,Abelianization.map_of _ _⟩
  have hak : af.ker = ⊥ := by
    rw [ker_abelianization_map_of_surjective f hf,Subgroup.map_eq_bot_iff]
    rwa [Abelianization.ker_of]
  let a := MulEquiv.ofBijective af ⟨(MonoidHom.ker_eq_bot_iff _).mp hak,ha⟩
  exact (Nat.card_congr a.toEquiv).symm

/-- Passing to a quotient by a derived subgroup leaves the order of the
abelianization unchanged. -/
theorem abelianization_card_eq_of_quotient_le_commutator (N : Subgroup G) [N.Normal]
    (hN : N ≤ commutator G) : Nat.card (Abelianization (G ⧸ N)) = Nat.card (Abelianization G) :=
  abelianization_card_eq_of_surjective_ker_le_commutator (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N) (by rwa [QuotientGroup.ker_mk'])

/-- Dividing the order formula for an onto map by the abelianization orders
compares the two derived orders exactly. -/
theorem binary_derived_card_mul_pow_of_abelianization [Finite G] [Finite H]
    (f : G →* H) (hf : Function.Surjective f) (d r : ℕ)
    (hG : Nat.card (Abelianization G) = 2^(d+r)) (hH : Nat.card (Abelianization H) = 2^r) :
    2^d * Nat.card (commutator G) = Nat.card f.ker * Nat.card (commutator H) := by
  have hg := (commutator G).card_mul_index
  change Nat.card (commutator G) * Nat.card (Abelianization G) = Nat.card G at hg
  have hh := (commutator H).card_mul_index
  change Nat.card (commutator H) * Nat.card (Abelianization H) = Nat.card H at hh
  have h := Subgroup.card_ker_mul_card_of_surjective hf
  rw [←hg,←hh,hG,hH,pow_add] at h
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (2 : ℕ)^r)
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h.symm

/-- The literal map to the retained top quotient. -/
def binaryRetainedTopMap (beta : G →* H) (N : Subgroup G) [N.Normal] [(N.map beta).Normal] :
    G ⧸ N →* H ⧸ N.map beta :=
  QuotientGroup.map N (N.map beta) beta (Subgroup.le_comap_map _ _)

@[simp] theorem binaryRetainedTopMap_apply_mk (beta : G →* H) (N : Subgroup G)
    [N.Normal] [(N.map beta).Normal] (g : G) :
    binaryRetainedTopMap beta N (QuotientGroup.mk' N g) = QuotientGroup.mk' (N.map beta) (beta g) := rfl

theorem binaryRetainedTopMap_surjective (beta : G →* H) (hbeta : Function.Surjective beta)
    (N : Subgroup G) [N.Normal] [(N.map beta).Normal] : Function.Surjective (binaryRetainedTopMap beta N) :=
  QuotientGroup.map_surjective_of_surjective N (N.map beta) beta
    ((QuotientGroup.mk'_surjective _).comp hbeta) _

theorem binaryRetainedTopMap_ker (beta : G →* H) (N : Subgroup G)
    [N.Normal] [(N.map beta).Normal] :
    (binaryRetainedTopMap beta N).ker = beta.ker.map (QuotientGroup.mk' N) := by
  rw [binaryRetainedTopMap,QuotientGroup.ker_map,Subgroup.comap_map_eq,Subgroup.map_sup,
    QuotientGroup.map_mk'_self,bot_sup_eq]

/-- The image of the original quotient center is the image of its exact
preimage under the original top map and its retained quotient. -/
theorem binaryRetainedTopMap_center_image (beta : G →* H) (N : Subgroup G)
    [N.Normal] [(N.map beta).Normal] :
    (Subgroup.center (G ⧸ N)).map (binaryRetainedTopMap beta N) =
      (((Subgroup.center (G ⧸ N)).comap (QuotientGroup.mk' N)).map beta).map
        (QuotientGroup.mk' (N.map beta)) := by
  let q := QuotientGroup.mk' N
  let qTop := QuotientGroup.mk' (N.map beta)
  let Z := Subgroup.center (G ⧸ N)
  have hcomp : (binaryRetainedTopMap beta N).comp q = qTop.comp beta := by
    ext g
    exact binaryRetainedTopMap_apply_mk beta N g
  calc
    Z.map (binaryRetainedTopMap beta N) = ((Z.comap q).map q).map (binaryRetainedTopMap beta N) := by
      rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N)]
    _ = ((Z.comap q).map beta).map qTop := by
      rw [Subgroup.map_map,Subgroup.map_map,hcomp]

end Erdos1162
