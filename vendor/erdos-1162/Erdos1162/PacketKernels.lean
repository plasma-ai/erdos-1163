module

public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-!
# Invariant subgroups of packet powers

`PacketInvariant a W` says that a subgroup `W ≤ V^t` is preserved by every simultaneous coordinate
change `a b`. When the coordinate automorphisms are transitive on the nonidentity elements of each
coordinate, an invariant subgroup is a graph over a set of pivot coordinates, determined by one row
per pivot, and `card_packet_invariant_le` bounds the number of invariant subgroups by
`2^t · |V|^⌊t²/4⌋`.
-/

@[expose] public section

namespace Erdos1162

section Coordinates

variable {t : ℕ} {V B : Type*} [Group V]

private def packetRestrict (S : Finset (Fin t)) (W : Subgroup (Fin t → V)) :
    W →* (S → V) where
  toFun x i := x.val i.val
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The subgroup is preserved by every simultaneous change of coordinates. -/
def PacketInvariant (a : B → Fin t → MulAut V) (W : Subgroup (Fin t → V)) : Prop :=
  ∀ b x, x ∈ W → (fun i => a b i (x i)) ∈ W

private theorem packet_pivots (a : B → Fin t → MulAut V)
    (ha : ∀ i (x y : V), x ≠ 1 → y ≠ 1 → ∃ b, a b i x = y)
    (W : Subgroup (Fin t → V)) (hW : PacketInvariant a W) :
    ∃ S : Finset (Fin t), Function.Bijective (packetRestrict S W) := by
  classical
  let good := Finset.univ.filter (fun S : Finset (Fin t) => Function.Surjective (packetRestrict S W))
  have he : ∅ ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => ⟨1, funext fun i => by
    exact (Finset.notMem_empty i.val i.property).elim⟩⟩
  obtain ⟨S,hS,hmax⟩ := good.exists_max_image Finset.card ⟨_,he⟩
  have hs := (Finset.mem_filter.mp hS).2
  refine ⟨S, (injective_iff_map_eq_one _).mpr ?_, hs⟩
  intro x hx
  by_contra hne
  obtain ⟨j,hj⟩ : ∃ j, x.val j ≠ 1 := by
    by_contra! h
    exact hne (Subtype.ext (funext h))
  have hxS (i : S) : x.val i.val = 1 := congrFun hx i
  have hjS : j ∉ S := fun h => hj (hxS ⟨j,h⟩)
  have lift (z : V) : ∃ k : W, k.val j = z ∧ ∀ i : S, k.val i.val = 1 := by
    by_cases hz : z = 1
    · exact ⟨1,hz.symm,fun _ => rfl⟩
    obtain ⟨b,hb⟩ := ha j _ z hj hz
    exact ⟨⟨_,hW b x.val x.property⟩, hb, fun i => by
      change a b i.val (x.val i.val) = 1
      rw [hxS i, map_one]⟩
  have hsur : Function.Surjective (packetRestrict (insert j S) W) := by
    intro y
    obtain ⟨u,hu⟩ := hs (fun i => y ⟨i.val,Finset.mem_insert_of_mem i.property⟩)
    obtain ⟨k,hkj,hk⟩ := lift ((u.val j)⁻¹ * y ⟨j,Finset.mem_insert_self j S⟩)
    refine ⟨u*k, funext fun i => ?_⟩
    change u.val i.val * k.val i.val = y i
    rcases i with ⟨i,hi⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simp [hkj]
    · rw [hk ⟨i,hi⟩, mul_one]
      exact congrFun hu ⟨i,hi⟩
  have := hmax (insert j S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsur⟩)
  rw [Finset.card_insert_of_notMem hjS] at this
  omega

private theorem packet_pivot_rows_determine (a : B → Fin t → MulAut V)
    (ha : ∀ i (x y : V), x ≠ 1 → y ≠ 1 → ∃ b, a b i x = y)
    {v : V} (hv : v ≠ 1) (S : Finset (Fin t)) (W U : Subgroup (Fin t → V))
    (hW : PacketInvariant a W) (hU : PacketInvariant a U)
    (hinj : Function.Injective (packetRestrict S W)) (rows : S → Fin t → V)
    (hw : ∀ i, rows i ∈ W) (hu : ∀ i, rows i ∈ U)
    (hr : ∀ i j : S, rows i j.val = Pi.mulSingle (M := fun _ => V) i v j) : W ≤ U := by
  classical
  let T := W ⊓ U
  let f := packetRestrict S T
  have htop : f.range = ⊤ := by
    apply top_unique
    have he : (⊤ : Subgroup (S → V)) = Subgroup.pi Set.univ (fun _ => ⊤) := (Subgroup.pi_top _).symm
    rw [he, Subgroup.pi_le_iff]
    intro i z hz
    obtain ⟨x,_,rfl⟩ := hz
    by_cases hx : x = 1
    · subst x
      simp
    obtain ⟨b,hb⟩ := ha i.val v x hv hx
    refine ⟨⟨_,hW b _ (hw i),hU b _ (hu i)⟩,funext fun j => ?_⟩
    change a b j.val (rows i j.val) = Pi.mulSingle (M := fun _ => V) i x j
    rw [hr]
    by_cases hij : j = i
    · subst j
      simpa using hb
    · simp [Pi.mulSingle_eq_of_ne hij]
  intro x hx
  obtain ⟨y,hy⟩ := MonoidHom.range_eq_top.mp htop (packetRestrict S W ⟨x,hx⟩)
  have he := hinj (a₁ := ⟨y.val,y.property.1⟩) (a₂ := ⟨x,hx⟩) hy
  have heq : y.val = x := congrArg Subtype.val he
  exact heq ▸ y.property.2

/-- An invariant subgroup is a graph over a set of pivot coordinates. For
each pivot it suffices to record one row on the complementary coordinates. -/
theorem card_packet_invariant_le [Finite V] [Nontrivial V] (a : B → Fin t → MulAut V)
    (ha : ∀ i (x y : V), x ≠ 1 → y ≠ 1 → ∃ b, a b i x = y) :
    Nat.card {W : Subgroup (Fin t → V) // PacketInvariant a W} ≤
      2^t * (Nat.card V)^(t^2/4) := by
  classical
  obtain ⟨v,hv⟩ := exists_ne (1 : V)
  let X := {W : Subgroup (Fin t → V) // PacketInvariant a W}
  let S (W : X) := (packet_pivots a ha W.val W.property).choose
  have bij (W : X) := (packet_pivots a ha W.val W.property).choose_spec
  let row (W : X) (i : S W) := ((bij W).2 (Pi.mulSingle (M := fun _ => V) i v)).choose
  have hr (W : X) (i j : S W) : (row W i).val j.val = Pi.mulSingle (M := fun _ => V) i v j :=
    congrFun (((bij W).2 (Pi.mulSingle (M := fun _ => V) i v)).choose_spec) j
  let Code := (I : Finset (Fin t)) × (I → ↥Iᶜ → V)
  let enc (W : X) : Code := ⟨S W, fun i j => (row W i).val j.val⟩
  have hi : Function.Injective enc := by
    intro W U he
    have decode (W : X) (I : Finset (Fin t)) (data : I → ↥Iᶜ → V) (e : enc W = ⟨I,data⟩) :
        ∃ rows : I → Fin t → V, (∀ i, rows i ∈ W.val) ∧ Function.Injective (packetRestrict I W.val) ∧
          (∀ i j : I, rows i j.val = Pi.mulSingle (M := fun _ => V) i v j) ∧ ∀ i (j : ↥Iᶜ), rows i j.val = data i j := by
      obtain rfl : S W = I := congrArg Sigma.fst e
      exact ⟨fun i => (row W i).val,fun i => (row W i).property,(bij W).1,hr W,
        fun i j => congrFun (congrFun (Sigma.mk.inj_iff.mp e).2.eq i) j⟩
    obtain ⟨r,hwr,hwj,hri,hro⟩ := decode W _ _ he
    have eqr (i : S U) : r i = (row U i).val := by
      funext j
      by_cases hj : j ∈ S U
      · exact (hri i ⟨j,hj⟩).trans (hr U i ⟨j,hj⟩).symm
      · exact hro i ⟨j,Finset.mem_compl.mpr hj⟩
    have hur (i : S U) : r i ∈ U.val := (eqr i) ▸ (row U i).property
    exact Subtype.ext (le_antisymm
      (packet_pivot_rows_determine a ha hv _ _ _ W.property U.property hwj r hwr hur hri)
      (packet_pivot_rows_determine a ha hv _ _ _ U.property W.property (bij U).1 r hur hwr hri))
  apply (Nat.card_le_card_of_injective enc hi).trans
  rw [show Nat.card Code = ∑ I : Finset (Fin t), Nat.card (I → ↥Iᶜ → V) from Nat.card_sigma]
  calc
    _ ≤ ∑ _I : Finset (Fin t), (Nat.card V)^(t^2/4) := by
      apply Finset.sum_le_sum
      intro I _
      simp only [Nat.card_fun, Nat.card_eq_fintype_card (α := ↥I), Nat.card_eq_fintype_card (α := ↥Iᶜ),
        Fintype.card_coe, Finset.card_compl, Fintype.card_fin, ← pow_mul]
      apply Nat.pow_le_pow_right Nat.card_pos
      apply (Nat.le_div_iff_mul_le (by decide)).mpr
      have hle : I.card ≤ t := by simpa using I.card_le_univ
      simpa only [Nat.add_sub_of_le hle, mul_assoc, mul_left_comm, mul_comm] using
        four_mul_le_sq_add I.card (t-I.card)
    _ = _ := by simp

end Coordinates

end Erdos1162
