import AffineStats.ForcedBad

/-! The affine (d+1)-flats and their parts in the proof of Claim 3.4. -/

open Function Module LinearMap
open scoped BigOperators Classical

namespace AffineStats

local notation "F₂" => ZMod 2

variable {V X E : Type*} [AddCommGroup V] [Module F₂ V] [AddCommGroup X] [Module F₂ X]
  [AddCommGroup E] [Module F₂ E]

/-- The thickening of the graph in the one direction w is a genuine affine subspace. -/
def pairedPart (q : V →ₗ[F₂] X) (π : X →ₗ[F₂] E) (p : AffineSections π) (w : ker π) :
    AffineSubspace F₂ V := (AffineSubspace.mk' p.2.val (F₂ ∙ w.val)).comap
      (q - p.1.val.comp (π.comp q)).toAffineMap

theorem mem_pairedPart (q : V →ₗ[F₂] X) (π : X →ₗ[F₂] E) (p : AffineSections π) (w : ker π) (x : V) :
    x ∈ pairedPart q π p w ↔ ∃ b : F₂, q x = affineSectionValue p (π (q x)) + b • w.val := by
  change q x - p.1.val (π (q x)) - p.2.val ∈ F₂ ∙ w.val ↔ _
  rw [Submodule.mem_span_singleton]
  exact exists_congr fun b ↦ by
    rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq]
    change _ ↔ q x = p.1.val (π (q x)) + p.2.val + b • w.val
    rw [eq_comm (a := q x)]
    abel_nf

private theorem shiftedSection_injective {π : X →ₗ[F₂] E} (p : AffineSections π) (w : ker π) (hw : w ≠ 0) :
    Injective (shiftedSection p w) := by
  obtain ⟨φ, hφ⟩ := Projective.exists_dual_eq_one F₂ (show w.val ≠ 0 from fun h ↦ hw (Subtype.ext h))
  intro t u eqv
  have hc (z : E) : t.1 z + t.2 = u.1 z + u.2 := by
    have he := congrArg (fun g ↦ affineSectionValue g z) eqv
    dsimp only at he
    rw [shifted_eval, shifted_eval] at he
    have h := congrArg φ (add_left_cancel he)
    simpa [hφ] using h
  have h0 : t.2 = u.2 := by simpa using hc 0
  apply Prod.ext _ h0
  ext z
  exact add_right_cancel (show t.1 z + u.2 = u.1 z + u.2 by simpa [h0] using hc z)

private theorem in_part_iff_section {d : ℕ} [FiniteDimensional F₂ V] (q : V →ₗ[F₂] X)
    (π : X →ₗ[F₂] E) (hq : Surjective q) (hd : finrank F₂ V = d + finrank F₂ (ker π))
    (p t : AffineSections π) (w : ker π) :
    (extensionOfSection q π hq hd t).val.val ≤ pairedPart q π p w ↔
      ∀ z, ∃ b : F₂, affineSectionValue t z = affineSectionValue p z + b • w.val := by
  constructor
  · intro sub z
    obtain ⟨x,hx⟩ := hq (affineSectionValue t z)
    have hz : π (q x) = z := (congrArg π hx).trans (eval_projects t z)
    have h := (mem_pairedPart q π p w x).mp (sub ((mem_extensionOfSection ..).mpr (hz ▸ hx)))
    rw [hz, hx] at h
    exact h
  · intro h x hx
    obtain ⟨b,hb⟩ := h (π (q x))
    exact (mem_pairedPart ..).mpr ⟨b, ((mem_extensionOfSection ..).mp hx).trans hb⟩

private theorem is_shift_iff {π : X →ₗ[F₂] E} (p t : AffineSections π) (w : ker π) (hw : w ≠ 0) :
    (∃ l, shiftedSection p w l = t) ↔ ∀ z, ∃ b : F₂, affineSectionValue t z = affineSectionValue p z + b • w.val := by
  constructor
  · rintro ⟨l,rfl⟩ z
    exact ⟨_, shifted_eval p w l z⟩
  · intro h
    obtain ⟨φ,hφ⟩ := Projective.exists_dual_eq_one F₂ (show w.val ≠ 0 from fun h ↦ hw (Subtype.ext h))
    let l := φ.comp (t.1.val - p.1.val)
    let c := φ (t.2.val - p.2.val)
    refine ⟨(l,c), equal_sections _ _ (fun z ↦ ?_)⟩
    obtain ⟨b,hb⟩ := h z
    have hz : l z + c = φ (affineSectionValue t z - affineSectionValue p z) := by
      simp [l, c, affineSectionValue]
      abel
    rw [hb, add_sub_cancel_left, map_smul, hφ, smul_eq_mul, mul_one] at hz
    rw [shifted_eval]
    exact (congrArg (fun r : F₂ ↦ affineSectionValue p z + r • w.val) hz).trans hb.symm

variable [FiniteDimensional F₂ V] [FiniteDimensional F₂ X] [FiniteDimensional F₂ E]

/-- Exactly the hyperplanes in the common thickening are obtained by the affine binary shifts. -/
noncomputable def partHyperplaneEquiv (q : V →ₗ[F₂] X) (π : X →ₗ[F₂] E) (hq : Surjective q) (hπ : Surjective π)
    {d : ℕ} (hd : finrank F₂ V = d + finrank F₂ (ker π)) (p : AffineSections π) (w : ker π) (hw : w ≠ 0) :
    (Dual F₂ E × F₂) ≃ {Q : ExtensionFamily (ker (π.comp q)) (ker q) d // Q.val.val ≤ pairedPart q π p w} := by
  let e := extensionEquiv q π hq hπ hd
  apply Equiv.ofBijective (fun t ↦ ⟨e (shiftedSection p w t),
    (in_part_iff_section q π hq hd p _ w).mpr ((is_shift_iff p _ w hw).mp ⟨t, rfl⟩)⟩)
  constructor
  · intro t u h
    exact shiftedSection_injective p w hw (e.injective (congrArg Subtype.val h))
  · intro Q
    obtain ⟨t,ht⟩ := e.surjective Q.val
    have sub : (extensionOfSection q π hq hd t).val.val ≤ pairedPart q π p w := by
      change (e t).val.val ≤ _
      rw [ht]
      exact Q.property
    obtain ⟨l,hl⟩ := (is_shift_iff p t w hw).mpr ((in_part_iff_section q π hq hd p t w).mp sub)
    exact ⟨l, Subtype.ext ((congrArg e hl).trans ht)⟩

theorem part_hyperplanes_card (q : V →ₗ[F₂] X) (π : X →ₗ[F₂] E) (hq : Surjective q) (hπ : Surjective π)
    {d : ℕ} (hd : finrank F₂ V = d + finrank F₂ (ker π)) (p : AffineSections π) (w : ker π) (hw : w ≠ 0) :
    Nat.card {Q : ExtensionFamily (ker (π.comp q)) (ker q) d // Q.val.val ≤ pairedPart q π p w} =
      2 ^ (finrank F₂ E + 1) := by
  rw [← Nat.card_congr (partHyperplaneEquiv q π hq hπ hd p w hw), Nat.card_prod,
    Module.natCard_eq_pow_finrank (K := F₂) (V := Dual F₂ E), Nat.card_zmod, Subspace.dual_finrank_eq, pow_succ]

omit [FiniteDimensional F₂ X] [FiniteDimensional F₂ E] in
/-- Geometrically, the part's ambient affine space is exactly Q ∪ (Q + w₀), where q w₀ = w. -/
theorem pairedPart_eq_union (q : V →ₗ[F₂] X) (π : X →ₗ[F₂] E) (hq : Surjective q)
    {d : ℕ} (hd : finrank F₂ V = d + finrank F₂ (ker π)) (p : AffineSections π) (w : ker π)
    (w₀ : V) (lift : q w₀ = w.val) :
    (pairedPart q π p w : Set V) =
      ((extensionOfSection q π hq hd p).val.val : Set V) ∪
        ((fun v : V ↦ v+w₀) '' ((extensionOfSection q π hq hd p).val.val : Set V)) := by
  let G := (extensionOfSection q π hq hd p).val.val
  have h0 : π (q w₀) = 0 := lift ▸ w.property
  ext x
  rw [SetLike.mem_coe, mem_pairedPart]
  constructor
  · rintro ⟨b,hb⟩
    fin_cases b
    · exact Or.inl ((mem_extensionOfSection ..).mpr (by simpa using hb))
    · refine Or.inr ⟨x-w₀, (mem_extensionOfSection ..).mpr ?_, sub_add_cancel _ _⟩
      have hz : π (q (x - w₀)) = π (q x) := by rw [map_sub, map_sub, h0, sub_zero]
      rw [hz, map_sub, lift]
      exact sub_eq_iff_eq_add.mpr (by simpa using hb)
  · rintro (hx | ⟨y,hy,rfl⟩)
    · exact ⟨0, by simpa using (mem_extensionOfSection ..).mp hx⟩
    · refine ⟨1, ?_⟩
      have hz : π (q (y+w₀)) = π (q y) := by rw [map_add, map_add, h0, add_zero]
      rw [hz, map_add, lift, one_smul]
      exact congrArg (· + w.val) ((mem_extensionOfSection ..).mp hy)

omit [FiniteDimensional F₂ V] in
private theorem binary_union_direction {Q : AffineSubspace F₂ V} {o : V} (ho : o ∈ Q) (v : V) :
    (Q : Set V) ∪ (fun x : V ↦ x + v) '' (Q : Set V) =
      (AffineSubspace.mk' o (Q.direction ⊔ (F₂ ∙ v)) : Set V) := by
  have mem (x : V) : x ∈ Q ↔ x - o ∈ Q.direction := by
    conv_lhs => rw [← AffineSubspace.mk'_eq ho]
    rfl
  ext x
  change (x ∈ Q ∨ ∃ y ∈ Q, y + v = x) ↔ x - o ∈ Q.direction ⊔ (F₂ ∙ v)
  constructor
  · rintro (hx | ⟨y,hy,rfl⟩)
    · exact Submodule.mem_sup_left ((mem x).mp hx)
    · exact Submodule.mem_sup.mpr ⟨y-o, (mem y).mp hy, v, Submodule.mem_span_singleton_self _, by abel⟩
  · rintro hx
    obtain ⟨u,hu,z,hz,eqv⟩ := Submodule.mem_sup.mp hx
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hz
    fin_cases b
    · have he : u = x-o := by simpa using eqv
      exact Or.inl ((mem x).mpr (he ▸ hu))
    · refine Or.inr ⟨u+o, (mem (u+o)).mpr (by simpa using hu), ?_⟩
      have he : u+v = x-o := by simpa using eqv
      rw [← sub_add_cancel x o, ← he]
      abel

omit [FiniteDimensional F₂ X] [FiniteDimensional F₂ E] in
/-- The thickened graph has dimension exactly one larger than its members. -/
theorem pairedPart_finrank (q : V →ₗ[F₂] X) (π : X →ₗ[F₂] E) (hq : Surjective q)
    {d : ℕ} (hd : finrank F₂ V = d + finrank F₂ (ker π)) (p : AffineSections π) (w : ker π) (hw : w ≠ 0) :
    finrank F₂ (pairedPart q π p w).direction = d+1 := by
  let Q := extensionOfSection q π hq hd p
  obtain ⟨o,ho⟩ := Q.val.property.1
  obtain ⟨v,hv⟩ := hq w.val
  have nzero : w.val ≠ 0 := fun h ↦ hw (Subtype.ext h)
  have nv : v ≠ 0 := by intro h; exact nzero (hv.symm.trans (h ▸ q.map_zero))
  have houtside : v ∉ Q.val.val.direction := by
    intro hvD
    have hW : v ∈ ker (π.comp q) := (congrArg π hv).trans w.property
    have both : v ∈ Q.val.val.direction ⊓ ker (π.comp q) := ⟨hvD, hW⟩
    rw [Q.property] at both
    exact nzero (hv.symm.trans both)
  have disj : Disjoint Q.val.val.direction (F₂ ∙ v) := Submodule.disjoint_span_singleton.mpr (fun h ↦ (houtside h).elim)
  have eqv : pairedPart q π p w = AffineSubspace.mk' o (Q.val.val.direction ⊔ (F₂ ∙ v)) :=
    SetLike.coe_injective ((pairedPart_eq_union q π hq hd p w v hv).trans (binary_union_direction ho v))
  have hdim := Q.val.val.direction.finrank_sup_add_finrank_inf_eq (F₂ ∙ v)
  rw [disj.eq_bot, finrank_bot, add_zero, Q.val.property.2, finrank_span_singleton nv] at hdim
  rw [eqv, AffineSubspace.direction_mk', hdim]

omit [FiniteDimensional F₂ V] [FiniteDimensional F₂ X] [FiniteDimensional F₂ E] in
private theorem part_shift_eq (q : V →ₗ[F₂] X) (π : X →ₗ[F₂] E) (p : AffineSections π)
    (w : ker π) (t : Dual F₂ E × F₂) : pairedPart q π (shiftedSection p w t) w = pairedPart q π p w := by
  ext x
  rw [mem_pairedPart, mem_pairedPart, shifted_eval]
  let c := t.1 (π (q x)) + t.2
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨c+b, by simpa only [c, add_smul, add_assoc] using hb⟩
  · rintro ⟨b,hb⟩
    refine ⟨b-c, ?_⟩
    rw [hb]
    simp only [map_add, eval_projects, map_smul, show π w.val = 0 from w.property, smul_zero, add_zero, c, sub_smul]
    abel

omit [FiniteDimensional F₂ X] [FiniteDimensional F₂ E] in
/-- The flat lies in the given part precisely when its own thickened space is that part. -/
theorem pairedPart_eq_iff_contained (q : V →ₗ[F₂] X) (π : X →ₗ[F₂] E) (hq : Surjective q)
    {d : ℕ} (hd : finrank F₂ V = d + finrank F₂ (ker π)) (p t : AffineSections π) (w : ker π) (hw : w ≠ 0) :
    pairedPart q π t w = pairedPart q π p w ↔ (extensionOfSection q π hq hd t).val.val ≤ pairedPart q π p w := by
  constructor
  · intro h
    rw [← h, in_part_iff_section]
    exact fun z ↦ ⟨0, by simp⟩
  · intro h
    obtain ⟨l,rfl⟩ := (is_shift_iff p t w hw).mpr ((in_part_iff_section q π hq hd p t w).mp h)
    exact part_shift_eq q π p w l

/-- Distinct geometric parts are counted once each, as affine subspaces of the ambient V. -/
theorem pairedParts_count [Finite V] (q : V →ₗ[F₂] X) (π : X →ₗ[F₂] E)
    (hq : Surjective q) (hπ : Surjective π) {d a : ℕ} (hd : finrank F₂ V = d + finrank F₂ (ker π))
    (dimE : finrank F₂ E + 1 = a) (dimW : finrank F₂ (ker π) = a) (w : ker π) (hw : w ≠ 0) :
    Nat.card (Set.range (fun p : AffineSections π ↦ pairedPart q π p w)) = 2 ^ (a^2-a) := by
  classical
  let parts := Set.range (fun p : AffineSections π ↦ pairedPart q π p w)
  let key (p : AffineSections π) : parts := ⟨pairedPart q π p w, p, rfl⟩
  letI : Finite X := Finite.of_surjective q hq
  letI : Finite E := Finite.of_surjective π hπ
  letI : Finite (E →ₗ[F₂] X) := Finite.of_injective (fun f : E →ₗ[F₂] X ↦ (f : E → X)) DFunLike.coe_injective
  letI : Finite parts := Finite.of_surjective key (fun ⟨_, p, h⟩ ↦ ⟨p, Subtype.ext h⟩)
  letI : Fintype parts := Fintype.ofFinite _
  have fiber (J : parts) : Nat.card {t : AffineSections π // key t = J} = 2^a := by
    obtain ⟨S,p,rfl⟩ := J
    let e := extensionEquiv q π hq hπ hd
    let sub := e.subtypeEquiv
      (p := fun t ↦ key t = key p) (q := fun Q ↦ Q.val.val ≤ pairedPart q π p w) (fun t ↦ by
        dsimp only
        rw [Subtype.ext_iff]
        exact pairedPart_eq_iff_contained q π hq hd p t w hw)
    exact (Nat.card_congr sub).trans ((part_hyperplanes_card q π hq hπ hd p w hw).trans (congrArg (2^·) dimE))
  have htotal := Nat.card_congr (Equiv.sigmaFiberEquiv key)
  rw [Nat.card_sigma] at htotal
  simp only [fiber, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id,
    ← Nat.card_eq_fintype_card, card_affineSections π hπ, dimE, dimW] at htotal
  change Nat.card parts = _
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ a by positivity)
  rw [htotal, ← pow_add, pow_two, Nat.sub_add_cancel]
  have hpos : 0 < a := by omega
  nlinarith

omit [FiniteDimensional F₂ V] [FiniteDimensional F₂ X] [FiniteDimensional F₂ E] in
/-- Intersecting Q⁺ with W gives exactly the two cosets at the ends of the quotient line. -/
theorem pairedPart_central_cosets (q : V →ₗ[F₂] X) (π : X →ₗ[F₂] E) (p : AffineSections π) (w : ker π) :
    (pairedPart q π p w : Set V) ∩ (ker (π.comp q) : Set V) =
      q ⁻¹' {p.2.val} ∪ q ⁻¹' {p.2.val + w.val} := by
  ext x
  change (x ∈ pairedPart q π p w ∧ π (q x) = 0) ↔ (q x = p.2.val ∨ q x = p.2.val + w.val)
  rw [mem_pairedPart]
  constructor
  · rintro ⟨⟨b,hb⟩,hz⟩
    rw [hz] at hb
    fin_cases b
    · exact Or.inl (by simpa [affineSectionValue] using hb)
    · exact Or.inr (by simpa [affineSectionValue] using hb)
  · rintro (hx|hx)
    · have hz := (congrArg π hx).trans p.2.property
      exact ⟨⟨0, by simpa [hz, affineSectionValue] using hx⟩, hz⟩
    · have hz : π (q x) = 0 := by rw [hx, map_add, show π p.2.val = 0 from p.2.property,
        show π w.val = 0 from w.property, zero_add]
      exact ⟨⟨1, by simpa [hz, affineSectionValue] using hx⟩, hz⟩

/-- Each half of the part consists of 2^(a−1) flats. It is picked out by
incidence with a lift of its distinguished endpoint. -/
theorem part_endpoint_count (q : V →ₗ[F₂] X) (π : X →ₗ[F₂] E) (hq : Surjective q) (hπ : Surjective π)
    {d : ℕ} (hd : finrank F₂ V = d + finrank F₂ (ker π)) (p : AffineSections π) (w : ker π) (hw : w ≠ 0)
    (b : F₂) (x : V) (hx : q x = p.2.val + b • w.val) :
    Nat.card {Q : {Q : ExtensionFamily (ker (π.comp q)) (ker q) d // Q.val.val ≤ pairedPart q π p w} //
      x ∈ Q.val.val.val} = 2 ^ finrank F₂ E := by
  let e := partHyperplaneEquiv q π hq hπ hd p w hw
  have hz : π (q x) = 0 := by
    rw [hx, map_add, map_smul, show π p.2.val = 0 from p.2.property, show π w.val = 0 from w.property]
    simp
  obtain ⟨φ,hφ⟩ := Projective.exists_dual_eq_one F₂ (show w.val ≠ 0 from fun h ↦ hw (Subtype.ext h))
  let sub := e.subtypeEquiv (p := fun t ↦ t.2 = b) (q := fun Q ↦ x ∈ Q.val.val.val) (fun t ↦ by
    change t.2 = b ↔ x ∈ (extensionOfSection q π hq hd (shiftedSection p w t)).val.val
    rw [mem_extensionOfSection, hz, shifted_eval, hx]
    simp only [affineSectionValue, map_zero, zero_add, add_right_inj]
    constructor
    · rintro rfl
      rfl
    · intro he
      simpa [hφ] using (congrArg φ he).symm)
  let fix : Dual F₂ E ≃ {t : Dual F₂ E × F₂ // t.2 = b} :=
    { toFun := fun l ↦ ⟨(l,b),rfl⟩
      invFun := fun t ↦ t.val.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨l,c⟩,h⟩ ↦ by change c=b at h; subst c; rfl }
  rw [← Nat.card_congr (fix.trans sub), Module.natCard_eq_pow_finrank (K := F₂),
    Nat.card_zmod, Subspace.dual_finrank_eq]

/-- The two bad members counted inside one fixed part are distinct ambient d-flats. -/
theorem two_bad_flats_in_geometric_part [Finite V] [Fintype E] [Nontrivial E]
    (q : V →ₗ[F₂] X) (π : X →ₗ[F₂] E) (hq : Surjective q) (hπ : Surjective π)
    {d : ℕ} (hd : finrank F₂ V = d + finrank F₂ (ker π)) (p : AffineSections π) (w : ker π)
    (hw : w ≠ 0) (A : Set V) (s : ℕ)
    (unequal : fiberMass q A p.2.val ≠ fiberMass q A (p.2.val + w.val)) :
    2 ≤ Nat.card {Q : {Q : ExtensionFamily (ker (π.comp q)) (ker q) d // Q.val.val ≤ pairedPart q π p w} //
      ((Q.val.val.val : Set V) ∩ A).ncard ≠ s} := by
  let M (z : E) (b : F₂) := fiberMass q A (affineSectionValue p z + b • w.val)
  have hM : M 0 0 ≠ M 0 1 := by simpa [M, affineSectionValue] using unequal
  let e := partHyperplaneEquiv q π hq hπ hd p w hw
  have eqv := e.subtypeEquiv (p := fun t ↦ partCount M t.1 t.2 ≠ s)
    (q := fun Q ↦ ((Q.val.val.val : Set V) ∩ A).ncard ≠ s) (fun t ↦ by
      change _ ↔ (((extensionOfSection q π hq hd (shiftedSection p w t)).val.val : Set V) ∩ A).ncard ≠ s
      rw [section_inter_ncard]
      simp only [shifted_eval]
      rfl)
  exact (two_bad_in_part M s hM).trans_eq (Nat.card_congr eqv)

end AffineStats
