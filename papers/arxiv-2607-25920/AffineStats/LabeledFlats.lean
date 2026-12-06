import AffineStats.Singleton
import AffineStats.Grassmann
import AffineStats.Cosets
import AffineStats.FlatTransport
import AffineStats.ProductBound

/-! Uniform independent frames and their associated affine flats in §4. -/

open Module Finset Filter
open scoped BigOperators Classical Topology

namespace AffineStats

section Geometry
variable {n d : ℕ}

/-- The affine d-flat described by an independent tuple and a base point. -/
noncomputable def frameFlat (v : Frame (Space n) d) (x : Space n) : Flat (Space n) d :=
  let U := Submodule.span (ZMod 2) (Set.range v.val)
  ⟨AffineSubspace.mk' x U, ⟨x, AffineSubspace.self_mem_mk' _ _⟩, by
    rw [AffineSubspace.direction_mk']; simpa [U] using finrank_span_eq_card v.property⟩

private abbrev FlatParameters (F : Flat (Space n) d) := Frame F.val.direction d × F.val

private def toFramePoint (p : (F : Flat (Space n) d) × FlatParameters F) :
    Frame (Space n) d × Space n :=
  (forgetPlane ⟨⟨p.1.val.direction,p.1.property.2⟩,p.2.1⟩,p.2.2.val)

private theorem recoverFlat (p : (F : Flat (Space n) d) × FlatParameters F) :
    frameFlat (toFramePoint p).1 (toFramePoint p).2 = p.1 := by
  apply Subtype.ext
  apply AffineSubspace.ext_of_direction_eq
  · exact (AffineSubspace.direction_mk' _ _).trans (span_forgetPlane _)
  · exact ⟨p.2.2.val, AffineSubspace.self_mem_mk' _ _, p.2.2.property⟩

private theorem toFramePoint_bijective (n d : ℕ) :
    Function.Bijective (toFramePoint (n := n) (d := d)) := by
  constructor
  · rintro ⟨F,v,x⟩ ⟨G,u,y⟩ eq
    have h := congrArg (fun p => frameFlat p.1 p.2) eq
    dsimp only at h
    rw [recoverFlat, recoverFlat] at h
    change F=G at h
    subst G
    have hv : v = u := by
      apply Subtype.ext
      funext j
      exact Subtype.ext (congrArg (fun p => p.1.val j) eq)
    have hx : x = y := Subtype.ext (congrArg Prod.snd eq)
    cases hv; cases hx; rfl
  · rintro ⟨v,x⟩
    obtain ⟨⟨U,u⟩,rfl⟩ := (forgetPlane_bijective (V := Space n) d).2 v
    let F := cosetFlat U (U.val.mkQ x)
    have hd : F.val.direction = U.val := AffineSubspace.direction_mk' _ _
    have hv : ∀ i, (u.val i).val ∈ F.val.direction := by intro i; rw [hd]; exact (u.val i).property
    let v' : Fin d → F.val.direction := fun i => ⟨u.val i,hv i⟩
    have hli : LinearIndependent (ZMod 2) v' :=
      LinearIndependent.of_comp F.val.direction.subtype (forgetPlane ⟨U,u⟩).property
    exact ⟨⟨F,⟨v',hli⟩,⟨x,(mem_cosetFlat U _ x).mpr rfl⟩⟩,rfl⟩

private noncomputable def framePointEquiv (n d : ℕ) :
    ((F : Flat (Space n) d) × FlatParameters F) ≃ Frame (Space n) d × Space n :=
  Equiv.ofBijective _ (toFramePoint_bijective n d)

private theorem parameters_card (F : Flat (Space n) d) :
    Nat.card (FlatParameters F) = (∏ i : Fin d, (2^d-2^i.val : ℕ)) * 2^d := by
  letI : Nonempty F.val := F.property.1.to_subtype
  have hV : Nat.card (Space d) = 2^d := by simp [Space, Nat.card_eq_fintype_card]
  rw [Nat.card_prod, Nat.card_congr (flatChart F).symm.toEquiv, hV]
  congr 1
  simpa [Frame, F.property.2, ZMod.card] using
    (card_linearIndependent (K := ZMod 2) (V := F.val.direction) (k := d) F.property.2.ge)

private def eventJoinEquiv (P : Flat (Space n) d → Prop) :
    ((F : {F : Flat (Space n) d // P F}) × FlatParameters F.val) ≃
       {p : (F : Flat (Space n) d) × FlatParameters F // P p.1} where
  toFun p := ⟨⟨p.1.val,p.2⟩,p.1.property⟩
  invFun p := ⟨⟨p.val.1,p.property⟩,p.val.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def eventFrameEquiv (P : Flat (Space n) d → Prop) :
    ((F : {F : Flat (Space n) d // P F}) × FlatParameters F.val) ≃
       {p : Frame (Space n) d × Space n // P (frameFlat p.1 p.2)} :=
  (eventJoinEquiv P).trans ((framePointEquiv n d).subtypeEquiv (fun p => by
    change P p.1 ↔ P (frameFlat (toFramePoint p).1 (toFramePoint p).2)
    rw [recoverFlat]))

/-- Every event on geometric flats has exactly the same number of independent
parametrizations per flat. This is the uniform marginal conditional on full rank. -/
theorem frame_events_card (P : Flat (Space n) d → Prop) :
    Nat.card {p : Frame (Space n) d × Space n // P (frameFlat p.1 p.2)} =
      Nat.card {F : Flat (Space n) d // P F} * ((∏ i : Fin d, (2^d-2^i.val : ℕ))*2^d) := by
  classical
  letI : Fintype {F : Flat (Space n) d // P F} := Fintype.ofFinite _
  rw [← Nat.card_congr (eventFrameEquiv P), Nat.card_sigma]
  change (∑ F : {F : Flat (Space n) d // P F}, Nat.card (FlatParameters F.val)) = _
  simp_rw [parameters_card]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  norm_cast

end Geometry

section Vertices
variable {n d : ℕ}

private def labelScalar (w : CubeLabel d) : Fin d → ZMod 2 :=
  fun i => if w i then 1 else 0

private theorem labelScalar_injective : Function.Injective (labelScalar (d := d)) := by
  intro w u h
  funext i
  have hh := congrFun h i
  cases hw : w i <;> cases hu : u i <;> simp_all [labelScalar]

private theorem label_sum (v : Fin d → Space n) (w : CubeLabel d) :
    (∑ i, if w i then v i else 0) = Fintype.linearCombination (ZMod 2) v (labelScalar w) := by
  rw [Fintype.linearCombination_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : w i <;> simp [labelScalar,h]

private def labelMap (v : Frame (Space n) d) (x : Space n) (w : CubeLabel d) :
    (frameFlat v x).val :=
  ⟨cubeVertex x v.val w, by
    apply AffineSubspace.mem_mk'.mpr
    change x + (∑ i, if w i then v.val i else 0) - x ∈ _
    rw [add_sub_cancel_left]
    apply Submodule.sum_mem
    intro i _
    cases w i <;> simp
    exact Submodule.subset_span ⟨i,rfl⟩⟩

/-- On a full-rank sample every geometric point of its affine flat occurs at one label. -/
noncomputable def cubeFrameEquiv (v : Frame (Space n) d) (x : Space n) :
    CubeLabel d ≃ (frameFlat v x).val := by
  apply Equiv.ofBijective (labelMap v x)
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,?_⟩
  · intro p q eq
    have e := congrArg Subtype.val eq
    change x + (∑ i, if p i then v.val i else 0) = x + (∑ i, if q i then v.val i else 0) at e
    rw [label_sum, label_sum] at e
    exact labelScalar_injective (v.property.fintypeLinearCombination_injective (add_left_cancel e))
  · let F := frameFlat v x
    letI : Nonempty F.val := F.property.1.to_subtype
    change Nat.card (CubeLabel d) = Nat.card F.val
    rw [Nat.card_congr (flatChart F).symm.toEquiv]
    simp [CubeLabel, Space, Nat.card_eq_fintype_card]

theorem frame_singleton_iff (v : Frame (Space n) d) (x : Space n) (A : Set (Space n)) :
    (∃! w, cubeVertex x v.val w ∈ A) ↔ (((frameFlat v x).val : Set (Space n)) ∩ A).ncard = 1 := by
  let F := frameFlat v x
  let e := cubeFrameEquiv v x
  change (∃! w, (e w).val ∈ A) ↔ ((F.val : Set (Space n)) ∩ A).ncard = 1
  rw [Set.ncard_eq_one]
  constructor
  · rintro ⟨w,hw,hu⟩
    refine ⟨(e w).val, Set.ext fun y => ?_⟩
    constructor
    · rintro ⟨hy,ha⟩
      obtain ⟨p,hp⟩ := e.surjective (⟨y,hy⟩ : F.val)
      have ep : (e p).val = y := congrArg Subtype.val hp
      exact ep.symm.trans (congrArg (fun q => (e q).val) (hu p (by change (e p).val ∈ A; rwa [ep])))
    · rintro rfl; exact ⟨(e w).property,hw⟩
  · rintro ⟨y,he⟩
    have hy : y ∈ (F.val : Set (Space n)) ∩ A := he ▸ Set.mem_singleton y
    obtain ⟨w,hw⟩ := e.surjective (⟨y,hy.1⟩ : F.val)
    have ew : (e w).val = y := congrArg Subtype.val hw
    refine ⟨w,by change (e w).val ∈ A; rw [ew]; exact hy.2,fun p hp => e.injective (Subtype.ext ?_)⟩
    have hmem : (e p).val ∈ (F.val : Set (Space n)) ∩ A := ⟨(e p).property,hp⟩
    rw [he] at hmem
    exact (Set.mem_singleton_iff.mp hmem).trans ew.symm

end Vertices

section Sampling
variable {n d : ℕ}

private abbrev Tuples (n d : ℕ) := (Fin d → Space n) × Space n

private def UniqueSample (A : Set (Space n)) (p : Tuples n d) : Prop :=
  ∃! w, cubeVertex p.2 p.1 w ∈ A

private noncomputable def labelFlag (A : Set (Space n)) (p : Tuples n d) : ℝ :=
  if UniqueSample A p then 1 else 0

private theorem singleton_fraction (A : Set (Space n)) :
    singletonCubeProb d A = (Nat.card {p : Tuples n d // UniqueSample A p} : ℝ) /
      (Nat.card (Fin d → Space n) * Nat.card (Space n)) := by
  classical
  change (𝔼 v, 𝔼 x, labelFlag A (v,x)) = _
  rw [← Finset.expect_product Finset.univ Finset.univ (labelFlag A), Finset.univ_product_univ,
    Fintype.expect_eq_sum_div_card]
  simp [labelFlag, Nat.card_eq_fintype_card, Fintype.card_subtype, Tuples]

private theorem good_frames_le (A : Set (Space n)) :
    Nat.card {p : Frame (Space n) d × Space n // (((frameFlat p.1 p.2).val : Set _) ∩ A).ncard = 1} ≤
      Nat.card {p : Tuples n d // UniqueSample A p} := by
  apply Nat.card_le_card_of_injective
    (fun p => ⟨(p.val.1.val,p.val.2),(frame_singleton_iff _ _ A).mpr p.property⟩)
  intro p q eq
  exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun t => t.val.1) eq))
    (congrArg (fun t => t.val.2) eq))

/-- Probability that d uniform directions in the ambient space are independent. -/
noncomputable def frameFraction (n d : ℕ) : ℝ :=
  Nat.card (Frame (Space n) d) / (Nat.card (Fin d → Space n) : ℝ)

private theorem total_frames (n d : ℕ) :
    Nat.card (Frame (Space n) d) * Nat.card (Space n) =
      Nat.card (Flat (Space n) d) * ((∏ i : Fin d, (2^d-2^i.val : ℕ))*2^d) := by
  have h := frame_events_card (n := n) (d := d) (fun _ => True)
  simpa only [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial)), Nat.card_prod] using h

/-- For every set the full-rank samples with a unique marked label contribute
their uniform geometric-flat marginal to the unconditional cube probability. -/
theorem frame_flat_comparison (A : Set (Space n)) :
    frameFraction n d * flatDensity d 1 A ≤ singletonCubeProb d A := by
  have count := good_frames_le (d := d) A
  rw [frame_events_card (fun F : Flat (Space n) d => ((F.val : Set _) ∩ A).ncard = 1)] at count
  have tot := total_frames n d
  let C := (∏ i : Fin d, (2^d-2^i.val : ℕ))*2^d
  let G := Nat.card {F : Flat (Space n) d // ((F.val : Set _) ∩ A).ncard = 1}
  let F := Nat.card (Flat (Space n) d)
  let v := Nat.card (Frame (Space n) d)
  let x := Nat.card (Space n)
  let t := Nat.card (Fin d → Space n)
  let good := Nat.card {p : Tuples n d // UniqueSample A p}
  have hC : (G : ℝ) * C ≤ good := by exact_mod_cast count
  have ht : (v : ℝ) * x = F * C := by exact_mod_cast tot
  have hx : (0 : ℝ)<x := by exact_mod_cast Nat.card_pos (α := Space n)
  have hT : (0 : ℝ)<t := by exact_mod_cast Nat.card_pos (α := Fin d → Space n)
  rw [singleton_fraction]
  change (v : ℝ)/t * (G/F) ≤ good/(t*x)
  by_cases z : F = 0
  · simp [z]; positivity
  have hF : (0 : ℝ) < F := by exact_mod_cast Nat.pos_of_ne_zero z
  apply (le_div_iff₀ (mul_pos hT hx)).mpr
  calc
    (v : ℝ)/t * (G/F) * (t*x) = (v*x)*G/F := by field_simp
    _ = (G:ℝ)*C := by rw [ht]; field_simp
    _ ≤ good := hC

end Sampling

section Degeneracy

/-- Exact probability of a nondegenerate labeled cube. -/
theorem frameFraction_product {n d : ℕ} (h : d ≤ n) :
    frameFraction n d = ∏ i : Fin d, (1-(2:ℝ)^i.val / 2^n) := by
  have rank : finrank (ZMod 2) (Space n) = n := by simp [Space]
  have cardF : Nat.card (Frame (Space n) d) = ∏ i : Fin d, (2^n-2^i.val : ℕ) := by
    simpa [Frame, rank, ZMod.card] using
      (card_linearIndependent (K := ZMod 2) (V := Space n) (k := d) (h.trans_eq rank.symm))
  have cardT : Nat.card (Fin d → Space n) = (2^n)^d := by simp [Space, Nat.card_eq_fintype_card]
  unfold frameFraction
  rw [cardF, cardT, Nat.cast_prod]
  push_cast
  have fac (i : Fin d) : (((2^n-2^i.val : ℕ) : ℝ) / 2^n) = 1-(2:ℝ)^i.val / 2^n := by
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by decide : 0<2) (i.isLt.le.trans h))]
    push_cast
    field_simp
  simp_rw [← fac]
  rw [Finset.prod_div_distrib]
  simp

/-- The union bound for sampling a dependent tuple, with explicit constant. -/
theorem degenerate_cube_bound {n d : ℕ} (h : d ≤ n) :
    1 - frameFraction n d ≤ ((2:ℝ)^d - 1)/2^n := by
  rw [frameFraction_product h]
  have h0 := (finite_product_remainder Finset.univ (fun i : Fin d => (2:ℝ)^i.val / 2^n)
    (fun i _ => ⟨by positivity, (div_le_one (by positivity)).mpr
      (pow_le_pow_right₀ (by norm_num) (i.isLt.le.trans h))⟩)).1
  have geom : (∑ i : Fin d, (2:ℝ)^i.val) = 2^d - 1 := by
    rw [Fin.sum_univ_eq_sum_range]
    simpa only [show (2:ℝ)-1=1 by norm_num, mul_one] using geom_sum_mul (2:ℝ) d
  simp_rw [div_eq_mul_inv] at h0 ⊢
  rw [← Finset.sum_mul, geom] at h0
  linarith

/-- For d fixed, the probability of full rank tends to one as n tends to infinity. -/
theorem frameFraction_tendsto (d : ℕ) : Tendsto (fun n => frameFraction n d) atTop (𝓝 1) := by
  have hpow : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hc : Continuous (fun t : ℝ => ∏ i : Fin d, (1 - (2:ℝ)^i.val*t)) := by fun_prop
  have ht := (hc.continuousAt (x := 0)).tendsto.comp hpow
  simp only [Function.comp_def, mul_zero, sub_zero, Finset.prod_const_one] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop d] with n hn
  rw [frameFraction_product hn]
  simp [div_eq_mul_inv]

end Degeneracy

end AffineStats
