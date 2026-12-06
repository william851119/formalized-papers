import AffineStats.Grassmann
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Restricting a linear projection to a random subspace, §2.1. -/

namespace AffineStats

open Module LinearMap Function

private abbrev F₂ := ZMod 2
variable {V W : Type*} [AddCommGroup V] [Module F₂ V] [AddCommGroup W] [Module F₂ W]

/-- The dimension of the kernel of the restriction is the dimension of the
intersection, viewed in the original ambient space. -/
theorem finrank_restriction_ker (π : V →ₗ[ZMod 2] W) (U : Submodule (ZMod 2) V) :
    finrank (ZMod 2) (ker (π.domRestrict U)) = finrank (ZMod 2) (U ⊓ ker π : Submodule (ZMod 2) V) := by
  change finrank F₂ ((ker π).comap U.subtype) = _
  rw [← U.finrank_map_subtype_eq ((ker π).comap U.subtype), Submodule.map_comap_subtype]

/-- Rank-nullity for the restriction to a plane, with the kernel written as
the intersection inside the original vector space. -/
theorem restriction_rank_add_intersection [FiniteDimensional (ZMod 2) V]
    (π : V →ₗ[ZMod 2] W) (U : Submodule (ZMod 2) V) :
    finrank (ZMod 2) (range (π.domRestrict U)) + finrank (ZMod 2) (U ⊓ ker π : Submodule (ZMod 2) V) =
      finrank (ZMod 2) U := by
  rw [← finrank_restriction_ker, finrank_range_add_finrank_ker]

/-- For a d-plane with target dimension d−k, the restriction is onto exactly
when the plane meets the kernel in dimension k. -/
theorem surjective_restriction_iff [FiniteDimensional (ZMod 2) V] [FiniteDimensional (ZMod 2) W]
    (π : V →ₗ[ZMod 2] W) (U : Submodule (ZMod 2) V) {d k : ℕ} (hkd : k ≤ d)
    (hu : finrank (ZMod 2) U = d) (hw : finrank (ZMod 2) W = d - k) :
    Surjective (π.domRestrict U) ↔ finrank (ZMod 2) (U ⊓ ker π : Submodule (ZMod 2) V) = k := by
  have h := restriction_rank_add_intersection π U
  rw [← range_eq_top]
  constructor
  · intro onto
    rw [onto, finrank_top] at h
    omega
  · intro meets
    apply Submodule.eq_top_of_finrank_eq
    omega

/-- The kernel dimension n−d+k in the source's range k≤d≤n. -/
theorem finrank_projection_kernel [FiniteDimensional (ZMod 2) V] (π : V →ₗ[ZMod 2] W)
    (onto : Surjective π) {n d k : ℕ} (hkd : k ≤ d) (hdn : d ≤ n)
    (hv : finrank (ZMod 2) V = n) (hw : finrank (ZMod 2) W = d-k) :
    finrank (ZMod 2) (ker π) = n-d+k := by
  have h := π.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr onto, finrank_top] at h
  omega

/-- Linear right inverses of π. Choosing one supplies the origin in the
affine space of all sections; their differences take values in ker π. -/
abbrev Sections (π : V →ₗ[ZMod 2] W) := {s : W →ₗ[ZMod 2] V // ∀ w, π (s w) = w}

private noncomputable def sectionEquiv (π : V →ₗ[F₂] W) (s : Sections π) :
    Sections π ≃ (W →ₗ[F₂] ker π) where
  toFun t := (t.val - s.val).codRestrict (ker π) (fun w => by simp [t.property, s.property])
  invFun f := ⟨s.val + (ker π).subtype.comp f, fun w => by simp [s.property]⟩
  left_inv t := by ext w; simp
  right_inv f := by ext w; simp

/-- The number of linear sections of a surjection, counted without choosing
bases of either ambient space. -/
theorem card_sections [FiniteDimensional (ZMod 2) V] [FiniteDimensional (ZMod 2) W]
    (π : V →ₗ[ZMod 2] W) (onto : Surjective π) :
    Nat.card (Sections π) = 2 ^ (finrank (ZMod 2) W * finrank (ZMod 2) (ker π)) := by
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective (range_eq_top.mpr onto)
  let t : Sections π := ⟨s, fun w => DFunLike.congr_fun hs w⟩
  let basis := Module.finBasis F₂ W
  rw [Nat.card_congr (sectionEquiv π t),
    Nat.card_congr ((basis.constr F₂).symm.toEquiv : (W →ₗ[F₂] ker π) ≃ _),
    Nat.card_fun, Module.natCard_eq_pow_finrank (K := F₂), Nat.card_zmod, Nat.card_fin,
    ← pow_mul, mul_comm]

/-- The d-planes on which π retains full target rank. -/
abbrev FullRankPlanes (π : V →ₗ[ZMod 2] W) (d : ℕ) :=
  {U : Plane V d // Surjective (π.domRestrict U.val)}

private abbrev Marked (π : V →ₗ[F₂] W) (d : ℕ) :=
  {p : FullRankPlanes π d × Sections π // range p.2.val ≤ p.1.val.val}

private def markedEquiv (π : V →ₗ[F₂] W) (d : ℕ) :
    ((U : FullRankPlanes π d) × Sections (π.domRestrict U.val.val)) ≃ Marked π d where
  toFun p := ⟨⟨p.1, ⟨p.1.val.val.subtype.comp p.2.val, p.2.property⟩⟩,
    fun _ ⟨w, hw⟩ => hw ▸ (p.2.val w).property⟩
  invFun p := ⟨p.val.1, ⟨p.val.2.val.codRestrict p.val.1.val.val
    (fun w => p.property ⟨w, rfl⟩), p.val.2.property⟩⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

private theorem section_disjoint (π : V →ₗ[F₂] W) (s : Sections π) :
    Disjoint (range s.val) (ker π) := by
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨w,rfl⟩ hw
  have : w = 0 := (s.property w).symm.trans hw
  simp [this]

private theorem section_injective (π : V →ₗ[F₂] W) (s : Sections π) : Injective s.val :=
  (show LeftInverse π s.val from s.property).injective

private theorem section_sup_meets (π : V →ₗ[F₂] W) (s : Sections π)
    (L : Submodule F₂ (ker π)) :
    (L.map (ker π).subtype ⊔ range s.val) ⊓ ker π = L.map (ker π).subtype := by
  rw [sup_inf_assoc_of_le _ ((ker π).map_subtype_le _), (section_disjoint π s).eq_bot, sup_bot_eq]

private theorem section_rebuild (π : V →ₗ[F₂] W) (s : Sections π) (U : Submodule F₂ V)
    (hs : range s.val ≤ U) :
    (U ⊓ ker π) ⊔ range s.val = U := by
  refine le_antisymm (sup_le inf_le_left hs) ?_
  intro v hv
  have ht : s.val (π v) ∈ U := hs ⟨_, rfl⟩
  apply Submodule.mem_sup.mpr
  exact ⟨v-s.val (π v), ⟨U.sub_mem hv ht, by simp [s.property]⟩, s.val (π v), ⟨_,rfl⟩, sub_add_cancel _ _⟩

variable [FiniteDimensional F₂ V] [FiniteDimensional F₂ W]

private def joinPlane (π : V →ₗ[F₂] W) (s : Sections π) {d k : ℕ}
    (hkd : k ≤ d) (hw : finrank F₂ W = d-k) (L : Plane (ker π) k) : Marked π d := by
  let A := L.val.map (ker π).subtype
  let U := A ⊔ range s.val
  have ha : finrank F₂ A = k := ((ker π).finrank_map_subtype_eq L.val).trans L.property
  have hb : finrank F₂ (range s.val) = d-k := (finrank_range_of_inj (section_injective π s)).trans hw
  have hdj : Disjoint A (range s.val) :=
    (section_disjoint π s).symm.mono_left ((ker π).map_subtype_le _)
  have hU := A.finrank_sup_add_finrank_inf_eq (range s.val)
  rw [hdj.eq_bot, finrank_bot, add_zero, ha, hb] at hU
  have dim : finrank F₂ U = d := by dsimp [U]; omega
  have lift_w (w : W) : s.val w ∈ U := (show range s.val ≤ U from le_sup_right) ⟨w,rfl⟩
  exact ⟨(⟨⟨U,dim⟩, fun w => ⟨⟨s.val w, lift_w w⟩,s.property w⟩⟩, s), le_sup_right⟩

private def meetPlane (π : V →ₗ[F₂] W) {d k : ℕ} (hkd : k ≤ d)
    (hw : finrank F₂ W = d-k) (p : Marked π d) : Plane (ker π) k :=
  ⟨p.val.1.val.val.comap (ker π).subtype, by
    rw [← (ker π).finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_comm]
    exact (surjective_restriction_iff π p.val.1.val.val hkd p.val.1.val.property hw).mp p.val.1.property⟩

private def sectionsAndKernelPlanes (π : V →ₗ[F₂] W) {d k : ℕ}
    (hkd : k ≤ d) (hw : finrank F₂ W = d-k) :
    Marked π d ≃ Sections π × Plane (ker π) k where
  toFun p := (p.val.2, meetPlane π hkd hw p)
  invFun p := joinPlane π p.1 hkd hw p.2
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> try rfl
    apply Subtype.ext
    apply Subtype.ext
    change (p.val.1.val.val.comap (ker π).subtype).map (ker π).subtype ⊔ range p.val.2.val = _
    rw [Submodule.map_comap_subtype, inf_comm, section_rebuild π _ _ p.property]
  right_inv p := by
    apply Prod.ext <;> try rfl
    apply Subtype.ext
    let K := ker π
    let U := p.2.val.map K.subtype ⊔ range p.1.val
    change U.comap K.subtype = p.2.val
    have lift : (U.comap K.subtype).map K.subtype = p.2.val.map K.subtype := by
      rw [Submodule.map_comap_subtype, inf_comm]
      exact section_sup_meets π p.1 p.2.val
    exact (Submodule.map_injective_of_injective (f := K.subtype) Subtype.val_injective) lift

/-- The exact finite count in §2.1. A good plane can be marked by a linear
section into it. Counting marked planes by the section in the ambient space
instead leaves a freely chosen k-plane in the projection's kernel. -/
theorem card_fullRankPlanes (π : V →ₗ[ZMod 2] W) (onto : Surjective π)
    {n d k : ℕ} (hkd : k ≤ d) (hdn : d ≤ n)
    (hv : finrank (ZMod 2) V = n) (hw : finrank (ZMod 2) W = d-k) :
    Nat.card (FullRankPlanes π d) = 2 ^ ((d-k)*(n-d)) * Nat.card (Plane (ker π) k) := by
  classical
  letI : Finite V := Module.finite_of_finite F₂
  letI : Finite W := Module.finite_of_finite F₂
  letI : Fintype (FullRankPlanes π d) := Fintype.ofFinite _
  letI (U : FullRankPlanes π d) : Finite (Sections (π.domRestrict U.val.val)) :=
    Finite.of_injective (fun s : Sections (π.domRestrict U.val.val) => (s.val : W → U.val.val))
      (DFunLike.coe_injective.comp Subtype.val_injective)
  let ksec (U : FullRankPlanes π d) := Sections (π.domRestrict U.val.val)
  have count (U : FullRankPlanes π d) : Nat.card (ksec U) = 2 ^ ((d-k)*k) := by
    change Nat.card (Sections _) = _
    rw [card_sections _ U.property, hw, finrank_restriction_ker,
      (surjective_restriction_iff π U.val.val hkd U.val.property hw).mp U.property]
  have e := (markedEquiv π d).trans (sectionsAndKernelPlanes π hkd hw)
  have h := Nat.card_congr e
  change Nat.card (Sigma ksec) = Nat.card (Sections π × Plane (ker π) k) at h
  rw [Nat.card_sigma, Nat.card_prod, card_sections π onto, hw,
    finrank_projection_kernel π onto hkd hdn hv hw] at h
  simp only [count, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, Nat.cast_id] at h
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ ((d-k)*k) by positivity)
  rw [h, Nat.mul_add, pow_add]
  ac_rfl

/-- Probability of full rank under the uniform choice of d-plane: exact count
of the event divided by the cardinality of its finite sample space. -/
theorem uniform_fullRank_fraction (π : V →ₗ[ZMod 2] W) (onto : Surjective π)
    {n d k : ℕ} (hkd : k ≤ d) (hdn : d ≤ n)
    (hv : finrank (ZMod 2) V = n) (hw : finrank (ZMod 2) W = d-k) :
    (Nat.card (FullRankPlanes π d) : ℝ) / Nat.card (Plane V d) =
      2 ^ ((d-k)*(n-d)) * Nat.card (Plane (ker π) k) / Nat.card (Plane V d) := by
  rw [card_fullRankPlanes π onto hkd hdn hv hw]
  push_cast
  rfl

/-- Equation (finite-rank-probability) in the paper's Gaussian product
notation. The left hand side is the uniform fraction of planes on which the
restriction of the given projection is surjective. -/
theorem uniform_rank_probability (π : V →ₗ[ZMod 2] W) (onto : Surjective π)
    {n d k : ℕ} (hkd : k ≤ d) (hdn : d ≤ n)
    (hv : finrank (ZMod 2) V = n) (hw : finrank (ZMod 2) W = d-k) :
    (Nat.card (FullRankPlanes π d) : ℝ) / Nat.card (Plane V d) =
      2 ^ ((d-k)*(n-d)) * gaussian (n-d+k) k / gaussian n d := by
  letI : Finite V := Module.finite_of_finite F₂
  have hk := finrank_projection_kernel π onto hkd hdn hv hw
  rw [uniform_fullRank_fraction π onto hkd hdn hv hw,
    grassmann_card (V := ker π) k (by omega), grassmann_card (V := V) d (by omega), hk, hv]

end AffineStats
