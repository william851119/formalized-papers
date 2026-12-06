import AffineStats.Cosets
import AffineStats.Rank

/-! Graphs of affine sections parameterize the extensions in Claim 3.3. -/

open Module Function LinearMap

namespace AffineStats

local notation "F₂" => ZMod 2

variable {V X E : Type*} [AddCommGroup V] [Module F₂ V] [AddCommGroup X] [Module F₂ X]
  [AddCommGroup E] [Module F₂ E]

/-- Flats whose direction meets the distinguished subspace W in precisely U. -/
abbrev ExtensionFamily (W U : Submodule F₂ V) (d : ℕ) :=
  {Q : Flat V d // Q.val.direction ⊓ W = U}

/-- The data of an affine section of π consist of a linear section and its value at zero. -/
abbrev AffineSections (π : X →ₗ[F₂] E) := Sections π × ker π

/-- Evaluating an affine section at a point of the quotient by W. -/
def affineSectionValue {π : X →ₗ[F₂] E} (p : AffineSections π) (z : E) : X := p.1.val z + p.2.val

private def residual (q : V →ₗ[F₂] X) (π : X →ₗ[F₂] E) (s : Sections π) : V →ₗ[F₂] ker π :=
  (q - s.val.comp (π.comp q)).codRestrict (ker π) (fun x ↦ by simp [s.property])

private theorem residual_onto (q : V →ₗ[F₂] X) (π : X →ₗ[F₂] E) (hq : Surjective q) (s : Sections π) :
    Surjective (residual q π s) := by
  intro y
  obtain ⟨x, hx⟩ := hq y.val
  exact ⟨x, Subtype.ext (by change q x - s.val (π (q x)) = y.val; rw [hx, show π y.val = 0 from y.property, map_zero, sub_zero])⟩

variable [FiniteDimensional F₂ V] [FiniteDimensional F₂ X] [FiniteDimensional F₂ E]

/-- The d-flat obtained by pulling back the graph of the affine section along q. -/
noncomputable def extensionOfSection (q : V →ₗ[F₂] X) (π : X →ₗ[F₂] E) (hq : Surjective q)
    {d : ℕ} (hd : finrank F₂ V = d + finrank F₂ (ker π)) (p : AffineSections π) :
    ExtensionFamily (ker (π.comp q)) (ker q) d := by
  let f := residual q π p.1
  let a := (residual_onto q π hq p.1 p.2).choose
  have h := f.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr (residual_onto q π hq p.1), finrank_top] at h
  refine ⟨⟨AffineSubspace.mk' a (ker f), AffineSubspace.mk'_nonempty _ _, ?_⟩, ?_⟩
  · rw [AffineSubspace.direction_mk']
    omega
  · rw [AffineSubspace.direction_mk']
    ext x
    change (f x = 0 ∧ π (q x) = 0) ↔ q x = 0
    constructor
    · rintro ⟨h1,h2⟩
      have h3 : q x - p.1.val (π (q x)) = 0 := congrArg Subtype.val h1
      simpa [h2] using h3
    · intro hx
      exact ⟨Subtype.ext (by change q x - p.1.val (π (q x)) = 0; simp [hx]), by simp [hx]⟩

omit [FiniteDimensional F₂ X] [FiniteDimensional F₂ E] in
theorem mem_extensionOfSection (q : V →ₗ[F₂] X) (π : X →ₗ[F₂] E) (hq : Surjective q)
    {d : ℕ} (hd : finrank F₂ V = d + finrank F₂ (ker π)) (p : AffineSections π) (x : V) :
    x ∈ (extensionOfSection q π hq hd p).val.val ↔ q x = affineSectionValue p (π (q x)) := by
  let f := residual q π p.1
  let a := (residual_onto q π hq p.1 p.2).choose
  have ha : f a = p.2 := (residual_onto q π hq p.1 p.2).choose_spec
  change f (x - a) = 0 ↔ _
  rw [map_sub, sub_eq_zero, ha, Subtype.ext_iff]
  change q x - p.1.val (π (q x)) = p.2.val ↔ _
  rw [sub_eq_iff_eq_add]
  simp only [affineSectionValue, add_comm]

omit [FiniteDimensional F₂ X] [FiniteDimensional F₂ E] in
private theorem extensionOfSection_inj (q : V →ₗ[F₂] X) (π : X →ₗ[F₂] E) (hq : Surjective q)
    {d : ℕ} (hd : finrank F₂ V = d + finrank F₂ (ker π)) : Injective (extensionOfSection q π hq hd) := by
  intro p t h
  have eqv (z : E) : affineSectionValue p z = affineSectionValue t z := by
    obtain ⟨x,hx⟩ := hq (affineSectionValue p z)
    have hz : π (q x) = z := by rw [hx]; simp [affineSectionValue, p.1.property, show π p.2.val = 0 from p.2.property]
    have hmem : x ∈ (extensionOfSection q π hq hd p).val.val :=
      (mem_extensionOfSection ..).mpr (hz ▸ hx)
    rw [h] at hmem
    have hh := (mem_extensionOfSection ..).mp hmem
    rw [hz, hx] at hh
    exact hh
  have hb : p.2 = t.2 := Subtype.ext (by simpa [affineSectionValue] using eqv 0)
  apply Prod.ext _ hb
  apply Subtype.ext
  ext z
  exact add_right_cancel (show p.1.val z + t.2.val = t.1.val z + t.2.val by simpa only [affineSectionValue, hb] using eqv z)

private theorem extensionOfSection_surj (q : V →ₗ[F₂] X) (π : X →ₗ[F₂] E) (hq : Surjective q)
    (hπ : Surjective π) {d : ℕ} (hd : finrank F₂ V = d + finrank F₂ (ker π)) :
    Surjective (extensionOfSection q π hq hd) := by
  intro Q
  let D := Q.val.val.direction
  let proj := π.comp q
  have hrq := q.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hq, finrank_top] at hrq
  have hrπ := π.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hπ, finrank_top] at hrπ
  have hD : finrank F₂ D = d := Q.val.property.2
  have hDU : D ⊓ ker proj = ker q := Q.property
  have onto : Surjective (proj.domRestrict D) := by
    apply (surjective_restriction_iff proj D (k := finrank F₂ (ker q)) (by omega) hD (by omega)).mpr
    rw [hDU]
  obtain ⟨t, ht⟩ := (proj.domRestrict D).exists_rightInverse_of_surjective (range_eq_top.mpr onto)
  let lift := D.subtype.comp t
  have hright (z : E) : π (q (lift z)) = z := DFunLike.congr_fun ht z
  let s : Sections π := ⟨q.comp lift, hright⟩
  obtain ⟨a,ha⟩ := Q.val.property.1
  let b : ker π := (residual q π s) a
  let p : AffineSections π := (s,b)
  refine ⟨p, Subtype.ext (Subtype.ext ?_)⟩
  ext x
  rw [mem_extensionOfSection]
  have hle : ker q ≤ D := hDU ▸ inf_le_left
  have hx : x ∈ Q.val.val ↔ x - a ∈ D := by
    rw [← AffineSubspace.mk'_eq ha]
    rfl
  rw [hx]
  change q x = q (lift (π (q x))) + (q a - q (lift (π (q a)))) ↔ x - a ∈ D
  let y := x - a - lift (π (q (x - a)))
  have hy : π (q y) = 0 := by dsimp [y]; rw [map_sub, map_sub, hright, sub_self]
  have hDlift : lift (π (q (x - a))) ∈ D := (t _).property
  have hz : q y = 0 ↔ x - a ∈ D := by
    constructor
    · intro h
      exact sub_add_cancel (x-a) (lift (π (q (x-a)))) ▸ D.add_mem (hle h) hDlift
    · intro h
      have hh : y ∈ D ⊓ ker proj := ⟨D.sub_mem h hDlift, hy⟩
      rw [hDU] at hh
      exact hh
  rw [← hz]
  dsimp only [y]
  simp only [map_sub]
  rw [sub_eq_zero, sub_eq_iff_eq_add, show q (lift (π (q x))) + (q a - q (lift (π (q a)))) =
    q (lift (π (q x))) - q (lift (π (q a))) + q a by abel]

/-- A concrete affine-section parameterization; q and π are the successive quotient maps. -/
noncomputable def extensionEquiv (q : V →ₗ[F₂] X) (π : X →ₗ[F₂] E) (hq : Surjective q)
    (hπ : Surjective π) {d : ℕ} (hd : finrank F₂ V = d + finrank F₂ (ker π)) :
    AffineSections π ≃ ExtensionFamily (ker (π.comp q)) (ker q) d :=
  Equiv.ofBijective _ ⟨extensionOfSection_inj q π hq hd, extensionOfSection_surj q π hq hπ hd⟩

omit [FiniteDimensional F₂ V] in
/-- A linear part and the value at zero may be chosen independently. -/
theorem card_affineSections (π : X →ₗ[F₂] E) (hπ : Surjective π) :
    Nat.card (AffineSections π) = 2 ^ ((finrank F₂ E + 1) * finrank F₂ (ker π)) := by
  rw [Nat.card_prod, card_sections π hπ, Module.natCard_eq_pow_finrank (K := F₂), Nat.card_zmod,
    Nat.add_mul, one_mul, pow_add]

/-- The quotient map V/U → V/W induced by U ≤ W. -/
def quotientStep (W U : Submodule F₂ V) (hUW : U ≤ W) : (V ⧸ U) →ₗ[F₂] (V ⧸ W) :=
  U.liftQ W.mkQ (by simpa using hUW)

omit [FiniteDimensional F₂ V] in
theorem quotientStep_surjective (W U : Submodule F₂ V) (hUW : U ≤ W) : Surjective (quotientStep W U hUW) := by
  intro z
  obtain ⟨x, rfl⟩ := W.mkQ_surjective z
  exact ⟨U.mkQ x, rfl⟩

omit [FiniteDimensional F₂ V] in
@[simp] theorem quotientStep_comp (W U : Submodule F₂ V) (hUW : U ≤ W) :
    (quotientStep W U hUW).comp U.mkQ = W.mkQ := U.liftQ_mkQ W.mkQ _

theorem finrank_quotientStep_ker (W U : Submodule F₂ V) (hUW : U ≤ W) :
    finrank F₂ (ker (quotientStep W U hUW)) = finrank F₂ W - finrank F₂ U := by
  have h := (quotientStep W U hUW).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr (quotientStep_surjective W U hUW), finrank_top] at h
  have hu := Submodule.finrank_quotient_add_finrank U
  have hw := Submodule.finrank_quotient_add_finrank W
  omega

/-- Specialized to the canonical quotients, the section parameterization describes the
actual flats whose directions meet W in U. -/
noncomputable def quotientExtensionEquiv (W U : Submodule F₂ V) (hUW : U ≤ W) {d : ℕ}
    (hd : finrank F₂ V = d + (finrank F₂ W - finrank F₂ U)) :
    AffineSections (quotientStep W U hUW) ≃ ExtensionFamily W U d := by
  have he := extensionEquiv U.mkQ (quotientStep W U hUW) U.mkQ_surjective
    (quotientStep_surjective W U hUW) (hd.trans (by rw [finrank_quotientStep_ker]))
  exact he.trans (Equiv.subtypeEquivRight fun F ↦ by rw [quotientStep_comp, Submodule.ker_mkQ, Submodule.ker_mkQ])

theorem card_extensionFamily (W U : Submodule F₂ V) (hUW : U ≤ W) {d : ℕ}
    (hd : finrank F₂ V = d + (finrank F₂ W - finrank F₂ U)) :
    Nat.card (ExtensionFamily W U d) = 2 ^ ((finrank F₂ (V ⧸ W) + 1) * (finrank F₂ W - finrank F₂ U)) := by
  rw [← Nat.card_congr (quotientExtensionEquiv W U hUW hd),
    card_affineSections _ (quotientStep_surjective W U hUW), finrank_quotientStep_ker]

/-- Claim 3.3 in the ambient dimensions n=d+a, dim W=d+1, codim_W U=a. -/
theorem card_extensions (W U : Submodule F₂ V) (hUW : U ≤ W) {d a : ℕ}
    (hV : finrank F₂ V = d + a) (hW : finrank F₂ W = d + 1) (hU : finrank F₂ U + a = d + 1) :
    Nat.card (ExtensionFamily W U d) = 2 ^ (a ^ 2) := by
  have hc : finrank F₂ W - finrank F₂ U = a := by omega
  have hr := Submodule.finrank_quotient_add_finrank W
  rw [card_extensionFamily W U hUW (hV.trans (by rw [hc])), hc,
    show finrank F₂ (V ⧸ W) + 1 = a by omega, pow_two]

/-- Under the codimension condition, having the prescribed direction intersection
is equivalent to meeting W in an entire affine coset of U. -/
theorem extension_iff_coset (W U : Submodule F₂ V) (hUW : U ≤ W) {d : ℕ}
    (hd : finrank F₂ V = d + (finrank F₂ W - finrank F₂ U)) (Q : Flat V d) :
    Q.val.direction ⊓ W = U ↔
      ∃ x ∈ W, Q.val ⊓ W.toAffineSubspace = AffineSubspace.mk' x U := by
  constructor
  · intro h
    have hv := Submodule.finrank_quotient_add_finrank W
    have hU := Submodule.finrank_mono hUW
    have hu : finrank F₂ U ≤ d := by have := Submodule.finrank_le W; omega
    have honto : Surjective (W.mkQ.domRestrict Q.val.direction) := by
      apply (surjective_restriction_iff _ _ hu Q.property.2 (by omega)).mpr
      rw [Submodule.ker_mkQ, h]
    obtain ⟨b,hb⟩ := Q.property.1
    obtain ⟨v,hv'⟩ := honto (-W.mkQ b)
    change W.mkQ v = -W.mkQ b at hv'
    let x := (v : V) + b
    have hx : x ∈ Q.val := AffineSubspace.vadd_mem_of_mem_direction v.property hb
    have hw : x ∈ W := by
      rw [← Submodule.ker_mkQ W]
      change W.mkQ ((v : V) + b) = 0
      rw [map_add, hv', neg_add_cancel]
    refine ⟨x, hw, AffineSubspace.ext_of_direction_eq ?_ ?_⟩
    · rw [AffineSubspace.direction_inf_of_mem hx (show x ∈ W.toAffineSubspace from hw),
        Submodule.toAffineSubspace_direction, AffineSubspace.direction_mk', h]
    · exact ⟨x, ⟨hx,hw⟩, AffineSubspace.self_mem_mk' _ _⟩
  · rintro ⟨x, hx, h⟩
    have hmem : x ∈ Q.val ⊓ W.toAffineSubspace := h ▸ AffineSubspace.self_mem_mk' _ _
    have he := congrArg AffineSubspace.direction h
    rwa [AffineSubspace.direction_inf_of_mem_inf hmem, Submodule.toAffineSubspace_direction,
      AffineSubspace.direction_mk'] at he

end AffineStats
