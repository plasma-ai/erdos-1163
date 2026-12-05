module

public import Erdos1162.SmallOrbitDeletion

/-!
# Orbit fibres through a quotient of the local group

For a surjection `π : U → Q`, defines `quotientImage`, `exteriorKernel`, the lifts `FibreAbove` and
the kernel restriction `restrictKernel`. `card_quotientImage_fibre_le_range` bounds the number of
full lifts of a fixed quotient fibre by the number of kernel restrictions times `|ker π|^(rank Q)`,
yielding `orbitQuotientMap_le_kernel_mul`. For `J ≤ S_b` and `|ker π| ≤ 2^k`,
`orbitQuotientMap_le_kernel_order` bounds the quotient map count from `J` to `U` by
`2^(k(b+2k+rank Q))` times the count to `Q`.
-/

@[expose] public section

open Equiv

namespace Erdos1162

namespace OrbitFibre

variable {G U Q : Type} [Group G] [Group U] [Group Q]
    {J : Subgroup G} (π : U →* Q)

private abbrev project := (MonoidHom.id G).prodMap π

/-- Project the local action through a quotient while retaining all exterior labels. -/
def quotientImage (hπ : Function.Surjective π) (S : OrbitFibre J U) : OrbitFibre J Q := by
  refine ⟨S.val.map ((MonoidHom.id G).prodMap π),?_,?_⟩
  · rw [Subgroup.map_map]
    exact S.property.1
  · rw [Subgroup.map_map]
    change S.val.map (π.comp (MonoidHom.snd ..)) = ⊤
    rw [← Subgroup.map_map,S.property.2,Subgroup.map_top_of_surjective _ hπ]

/-- The exterior elements paired with the identity in the quotient action. -/
abbrev exteriorKernel (T : OrbitFibre J Q) := T.val.comap (MonoidHom.inl G Q)

/-- The lifts of a prescribed compressed fibre, allowing arbitrary local
images over the whole quotient group. -/
abbrev FibreAbove (T : OrbitFibre J Q) :=
  {S : Subgroup (G × U) // S.map ((MonoidHom.id G).prodMap π) = T.val}

/-- The restriction to the local kernel retains the entire exterior kernel. -/
abbrev KernelRestriction (T : OrbitFibre J Q) :=
  {R : Subgroup (G × π.ker) // R.map (MonoidHom.fst ..) = exteriorKernel T}

def kernelRestriction {T : OrbitFibre J Q} (S : FibreAbove π T) : KernelRestriction π T := by
  let K := S.val.comap ((MonoidHom.id G).prodMap π.ker.subtype)
  refine ⟨K,?_⟩
  ext g
  change (∃ a ∈ K, (MonoidHom.fst G π.ker) a = g) ↔ (g,1) ∈ T.val
  rw [← S.property]
  constructor
  · rintro ⟨⟨x,k⟩,hx,rfl⟩
    exact ⟨(x,k.val),hx,Prod.ext rfl k.property⟩
  · rintro ⟨⟨x,u⟩,hx,hxu⟩
    exact ⟨(x,⟨u,congrArg Prod.snd hxu⟩),hx,congrArg Prod.fst hxu⟩

def asFibreAbove {hπ : Function.Surjective π} {T : OrbitFibre J Q}
    (S : {S : OrbitFibre J U // quotientImage π hπ S = T}) : FibreAbove π T :=
  ⟨S.val.val,congrArg Subtype.val S.property⟩

/-- The restriction above the trivial quotient coordinate is a full fibre
between the exterior kernel and the kernel of the local quotient. -/
def restrictKernel {hπ : Function.Surjective π} {T : OrbitFibre J Q}
    (S : OrbitFibre J U) (he : quotientImage π hπ S = T) : OrbitFibre (exteriorKernel T) π.ker := by
  let R := kernelRestriction π (asFibreAbove π ⟨S,he⟩)
  refine ⟨R.val,R.property,?_⟩
  apply top_unique
  intro k _
  have hk : k.val ∈ S.val.map (MonoidHom.snd ..) := by rw [S.property.2]; exact Subgroup.mem_top _
  obtain ⟨⟨x,u⟩,hx,hu⟩ := hk
  change u = k.val at hu
  subst u
  exact ⟨(x,k),hx,rfl⟩

/-- For a fixed projected subgroup, record its restriction to the two kernels
and one lift of each quotient generator. These data recover the entire subgroup. -/
private theorem card_lifts_of_restriction [Finite G] [Finite U] [Finite Q]
    (hπ : Function.Surjective π) (T : OrbitFibre J Q)
    {X R : Type} [Finite X] [Finite R] (f : X → FibreAbove π T) (hf : Function.Injective f)
    (r : X → R) (hr : ∀ x y, r x = r y → kernelRestriction π (f x) = kernelRestriction π (f y)) :
    Nat.card X ≤ Nat.card (Set.range r) * Nat.card π.ker ^ Group.rank Q := by
  classical
  obtain ⟨D,hD,hgen⟩ := Group.rank_spec Q
  have chooseRow (q : D) : ∃ g : G, (g,q.val) ∈ T.val := by
    have hq : q.val ∈ T.val.map (MonoidHom.snd ..) := by rw [T.property.2]; exact Subgroup.mem_top _
    obtain ⟨⟨g,t⟩,ht,rfl⟩ := hq
    exact ⟨g,ht⟩
  choose g hg using chooseRow
  let u (q : Q) := (hπ q).choose
  have hu (q : Q) : π (u q) = q := (hπ q).choose_spec
  have lifts (x : X) (q : D) : ∃ k : π.ker, (g q,k.val*u q.val) ∈ (f x).val := by
    have ht : (g q,q.val) ∈ (f x).val.map (project π) := by
      rw [(f x).property]
      exact hg q
    obtain ⟨⟨g',v⟩,hv,he⟩ := ht
    have he₁ : g' = g q := congrArg Prod.fst he
    have he₂ : π v = q.val := congrArg Prod.snd he
    exact ⟨⟨v*(u q.val)⁻¹,by change π _ = 1; simp [he₂,hu]⟩,by simpa [← he₁] using hv⟩
  choose k hk using lifts
  let enc (x : X) : Set.range r × (D → π.ker) := (⟨r x,x,rfl⟩,k x)
  have hi : Function.Injective enc := by
    intro x y h
    let loc := π.comp (MonoidHom.snd G U)
    let A := (f x).val ⊓ (f y).val
    have he : k x = k y := congrArg Prod.snd h
    have hrest := congrArg Subtype.val (hr x y (congrArg (fun z => z.1.val) h))
    have hA : A.map loc = ⊤ := by
      apply top_unique
      rw [← hgen]
      apply (Subgroup.closure_le _).mpr
      intro q hq
      let i : D := ⟨q,hq⟩
      exact ⟨(g i,(k x i).val*u q),⟨hk x i,he.symm ▸ hk y i⟩,by
        change π ((k x i).val*u q) = q
        rw [map_mul,(k x i).property,one_mul,hu]⟩
    apply hf
    apply Subtype.ext
    ext z
    have hz : loc z ∈ A.map loc := by rw [hA]; exact Subgroup.mem_top _
    obtain ⟨a,ha,hea⟩ := hz
    let d := z*a⁻¹
    have hd : π d.2 = 1 := by
      change π (z.2*a.2⁻¹) = 1
      change π a.2 = π z.2 at hea
      simp [hea]
    let t : G × π.ker := (d.1,⟨d.2,hd⟩)
    have hh : d ∈ (f x).val ↔ d ∈ (f y).val := Iff.of_eq (congrArg (fun S => t ∈ S) hrest)
    have back : d*a = z := by simp [d]
    constructor
    · intro hz
      exact back ▸ (f y).val.mul_mem (hh.mp ((f x).val.mul_mem hz ((f x).val.inv_mem ha.1))) ha.2
    · intro hz
      exact back ▸ (f x).val.mul_mem (hh.mpr ((f y).val.mul_mem hz ((f y).val.inv_mem ha.2))) ha.1
  simpa only [Nat.card_prod,Nat.card_fun,Nat.card_eq_fintype_card (α := ↥D),Fintype.card_coe,hD]
    using Nat.card_le_card_of_injective enc hi

/-- The first projection onto the quotient determines the outside restriction.
Lifts with any local image over the quotient are counted together. -/
theorem card_fibreAbove_le_range [Finite G] [Finite U] [Finite Q]
    (hπ : Function.Surjective π) (T : OrbitFibre J Q) :
    Nat.card (FibreAbove π T) ≤ Nat.card (Set.range (kernelRestriction (T := T) π)) *
      Nat.card π.ker ^ Group.rank Q :=
  card_lifts_of_restriction π hπ T id Function.injective_id (kernelRestriction π) (fun _ _ h => h)

/-- For a fixed projected subgroup, record its restriction to the two kernels
and one lift of each quotient generator. These data recover the entire subgroup. -/
theorem card_quotientImage_fibre_le_range [Finite G] [Finite U] [Finite Q]
    (hπ : Function.Surjective π) (T : OrbitFibre J Q) :
    Nat.card {S : OrbitFibre J U // quotientImage π hπ S = T} ≤
      Nat.card (Set.range (fun x : {S : OrbitFibre J U // quotientImage π hπ S = T} =>
        restrictKernel π x.val x.property)) * Nat.card π.ker ^ Group.rank Q :=
  card_lifts_of_restriction π hπ T (asFibreAbove π)
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun S : FibreAbove π T => S.val) h)))
    (fun x => restrictKernel π x.val x.property)
    (fun _ _ h => Subtype.ext (congrArg (fun S : OrbitFibre (exteriorKernel T) π.ker => S.val) h))

end OrbitFibre

/-- A lift of a fixed quotient action is determined by its kernel fibre and
one lift of each quotient generator. This also holds for nonsplit extensions. -/
theorem orbitQuotientMap_le_kernel_mul {G U Q : Type} [Group G] [Group U] [Group Q]
    [Finite G] [Finite U] [Finite Q] (J : Subgroup G) (π : U →* Q) (hπ : Function.Surjective π)
    (B : ℕ) (hB : ∀ F : Subgroup G, F ≤ J → Nat.card (OrbitQuotientMap F π.ker) ≤ B) :
    Nat.card (OrbitQuotientMap J U) ≤ B * Nat.card π.ker ^ Group.rank Q * Nat.card (OrbitQuotientMap J Q) := by
  classical
  let : Fintype (OrbitFibre J Q) := Fintype.ofFinite _
  rw [card_orbitQuotientMap_eq_fibre,card_orbitQuotientMap_eq_fibre]
  let f := OrbitFibre.quotientImage (J := J) π hπ
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  have bound (T : OrbitFibre J Q) : Nat.card (OrbitFibre T.exteriorKernel π.ker) ≤ B := by
    rw [← card_orbitQuotientMap_eq_fibre]
    apply hB
    intro g hg
    rw [← T.property.1]
    exact ⟨(g,1),hg,rfl⟩
  refine (Finset.sum_le_sum (fun T _ => (OrbitFibre.card_quotientImage_fibre_le_range π hπ T).trans
    (Nat.mul_le_mul_right _ ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans (bound T))))).trans_eq ?_
  simp [← Nat.card_eq_fintype_card,mul_comm]

/-- A kernel of order at most `2^k` contributes at most `k` bits per exterior
label and per quotient generator, with a quadratic cost for the kernel alone. -/
theorem orbitQuotientMap_le_kernel_order {b k : ℕ} {U Q : Type} [Group U] [Finite U]
    [Group Q] [Finite Q] (J : Subgroup (Perm (Fin b))) (π : U →* Q)
    (hπ : Function.Surjective π) (hK : Nat.card π.ker ≤ 2^k) :
    Nat.card (OrbitQuotientMap J U) ≤ 2^(k*(b+2*k+Group.rank Q)) * Nat.card (OrbitQuotientMap J Q) := by
  apply (orbitQuotientMap_le_kernel_mul J π hπ _ (fun F _ => small_orbit_quotient_maps_le F π.ker hK)).trans
  apply Nat.mul_le_mul_right
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK _)).trans_eq
  rw [← pow_mul,← pow_add]
  congr 1
  ring

end Erdos1162
