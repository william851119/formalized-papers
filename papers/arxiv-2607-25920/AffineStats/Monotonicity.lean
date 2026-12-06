import AffineStats.FlatTransport
import Mathlib.Algebra.Field.ZMod
import Mathlib.Topology.Order.MonotoneConvergence

/-! Averaging the flat statistic over hyperplanes, as in §1. -/

open Module
open scoped BigOperators Classical

namespace AffineStats

private noncomputable instance (m d : ℕ) : Fintype (Flat (Space m) d) := Fintype.ofFinite _

section Transport

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W]

private theorem finrank_map_direction (f : V →ᵃ[ZMod 2] W) (hf : Function.Injective f)
    (F : AffineSubspace (ZMod 2) V) :
    finrank (ZMod 2) (F.map f).direction = finrank (ZMod 2) F.direction := by
  rw [AffineSubspace.map_direction]
  exact (Submodule.equivMapOfInjective f.linear (f.linear_injective_iff.mpr hf) F.direction).finrank_eq.symm

private def pushFlat {d : ℕ} (f : V →ᵃ[ZMod 2] W) (hf : Function.Injective f) (F : Flat V d) :
    Flat W d :=
  ⟨F.val.map f, F.property.1.image f, (finrank_map_direction f hf F.val).trans F.property.2⟩

/-- The flats in the image of an affine embedding are precisely the images of flats in its domain. -/
private noncomputable def subflatEquiv {d : ℕ} (f : V →ᵃ[ZMod 2] W) (hf : Function.Injective f)
    (S : Set W) (hS : Set.range f = S) :
    Flat V d ≃ {F : Flat W d // (F.val : Set W) ⊆ S} where
  toFun F := ⟨pushFlat f hf F, by
    rintro _ ⟨x, _, rfl⟩
    exact hS ▸ Set.mem_range_self x⟩
  invFun F := by
    let pre := F.val.val.comap f
    have hmap : pre.map f = F.val.val := by
      apply SetLike.coe_injective
      exact Set.image_preimage_eq_of_subset (hS ▸ F.property)
    refine ⟨pre, ?_, ?_⟩
    · obtain ⟨y, hy⟩ := F.val.property.1
      have ⟨x, _, _⟩ := AffineSubspace.mem_map.mp (hmap.symm ▸ hy)
      exact ⟨x, ‹x ∈ pre›⟩
    · rw [← finrank_map_direction f hf pre, hmap]
      exact F.val.property.2
  left_inv F := Subtype.ext (AffineSubspace.comap_map_eq_of_injective hf F.val)
  right_inv F := by
    apply Subtype.ext
    apply Subtype.ext
    apply SetLike.coe_injective
    exact Set.image_preimage_eq_of_subset (hS ▸ F.property)

private theorem pushFlat_ncard {d : ℕ} (f : V →ᵃ[ZMod 2] W) (hf : Function.Injective f)
    (F : Flat V d) (A : Set W) :
    (((pushFlat f hf F).val : Set W) ∩ A).ncard = ((F.val : Set V) ∩ f ⁻¹' A).ncard := by
  change (f '' (F.val : Set V) ∩ A).ncard = _
  rw [← Set.image_inter_preimage, Set.ncard_image_of_injective _ hf]

end Transport

/-- Counting the same incident pairs first by hyperplane and then by their distinguished flat. -/
private theorem double_count_good {L R : Type*} [Fintype L] [Fintype R]
    (r : L → R → Prop) (p : L → Prop) :
    (∑ y : R, Nat.card {x : L // p x ∧ r x y}) =
      ∑ x : {x : L // p x}, Nat.card {y : R // r x y} := by
  classical
  rw [← Nat.card_sigma, ← Nat.card_sigma]
  apply Nat.card_congr
  exact
    { toFun := fun ⟨y, x⟩ ↦ ⟨⟨x.val, x.property.1⟩, ⟨y, x.property.2⟩⟩
      invFun := fun ⟨x, y⟩ ↦ ⟨y.val, ⟨x.val, x.property, y.property⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Coordinate d-flats exist for every ambient dimension at least d. -/
theorem nonempty_flat {d m : ℕ} (h : d ≤ m) : Nonempty (Flat (Space m) d) := by
  let b := Pi.basisFun (ZMod 2) (Fin m)
  let v := fun i : Fin d ↦ b (Fin.castLE h i)
  have hv : LinearIndependent (ZMod 2) v := b.linearIndependent.comp _ (Fin.castLE_injective _)
  let U := Submodule.span (ZMod 2) (Set.range v)
  exact ⟨⟨AffineSubspace.mk' (0 : Space m) U,
    ⟨0, AffineSubspace.self_mem_mk' _ _⟩, by
      rw [AffineSubspace.direction_mk']
      simpa [U] using finrank_span_eq_card hv⟩⟩

/-- An affine parametrization of H as an embedding in the ambient space. -/
noncomputable def chartMap {m n : ℕ} (H : Flat (Space m) n) : Space n →ᵃ[ZMod 2] Space m := by
  letI : Nonempty H.val := H.property.1.to_subtype
  exact H.val.subtype.comp (flatChart H).toAffineMap

private theorem chartMap_injective {m n : ℕ} (H : Flat (Space m) n) : Function.Injective (chartMap H) := by
  letI : Nonempty H.val := H.property.1.to_subtype
  exact Subtype.val_injective.comp (flatChart H).injective

private theorem chartMap_range {m n : ℕ} (H : Flat (Space m) n) : Set.range (chartMap H) = H.val := by
  letI : Nonempty H.val := H.property.1.to_subtype
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (flatChart H y).property
  · intro hx
    refine ⟨(flatChart H).symm ⟨x, hx⟩, ?_⟩
    change ((flatChart H ((flatChart H).symm ⟨x, hx⟩) : H.val) : Space m) = x
    simp

/-- View a d-flat in the affine coordinates of H as a d-flat in the ambient space. -/
noncomputable def chartFlat {m n d : ℕ} (H : Flat (Space m) n) (G : Flat (Space n) d) :
    Flat (Space m) d := pushFlat (chartMap H) (chartMap_injective H) G

private def autoFlats {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] {a : ℕ} (e : V ≃ᵃ[ZMod 2] W) :
    Flat V a ≃ Flat W a where
  toFun := pushFlat e.toAffineMap e.injective
  invFun := pushFlat e.symm.toAffineMap e.symm.injective
  left_inv F := by
    apply Subtype.ext
    apply SetLike.coe_injective
    change e.symm '' (e '' (F.val : Set V)) = _
    exact e.toEquiv.symm_image_image _
  right_inv F := by
    apply Subtype.ext
    apply SetLike.coe_injective
    change e '' (e.symm '' (F.val : Set W)) = _
    exact e.toEquiv.image_symm_image _

/-- An affine change of coordinates preserves the number of bad flats as an integer. -/
theorem bad_count_affine_equiv {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] (e : V ≃ᵃ[ZMod 2] W) (d s : ℕ) (A : Set W) :
    Nat.card {F : Flat V d // ((F.val : Set V) ∩ e ⁻¹' A).ncard ≠ s} =
      Nat.card {F : Flat W d // ((F.val : Set W) ∩ A).ncard ≠ s} := by
  apply Nat.card_congr
  apply (autoFlats (a := d) e).subtypeEquiv
  intro F
  change _ ↔ (((pushFlat e.toAffineMap e.injective F).val : Set W) ∩ A).ncard ≠ s
  rw [pushFlat_ncard]
  rfl

/-- An affine change of coordinates preserves the whole flat statistic. -/
theorem flatDensity_affine_equiv {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] (e : V ≃ᵃ[ZMod 2] W)
    (d s : ℕ) (A : Set W) : flatDensity d s (e ⁻¹' A) = flatDensity d s A := by
  let E := autoFlats (a := d) e
  let good := E.subtypeEquiv (p := fun F => ((F.val : Set V) ∩ (e ⁻¹' A)).ncard = s)
    (q := fun F => ((F.val : Set W) ∩ A).ncard = s) (fun F => by
      change _ ↔ (((pushFlat e.toAffineMap e.injective F).val : Set W) ∩ A).ncard = s
      rw [pushFlat_ncard]
      rfl)
  unfold flatDensity
  rw [Nat.card_congr good, Nat.card_congr E]

/-- All d-flats belong to equally many flats of any fixed dimension in the same ambient space. -/
theorem card_containing_flats_eq {m d : ℕ} (n : ℕ) (F G : Flat (Space m) d) :
    Nat.card {H : Flat (Space m) n // F.val ≤ H.val} = Nat.card {H : Flat (Space m) n // G.val ≤ H.val} := by
  obtain ⟨e, he⟩ := flat_transitive F G
  apply Nat.card_congr
  apply (autoFlats e).subtypeEquiv
  intro H
  change F.val ≤ H.val ↔ G.val ≤ H.val.map e.toAffineMap
  rw [← he]
  exact (Set.image_subset_image_iff e.injective).symm

private theorem sum_chart_counts {m n d : ℕ} (p : Flat (Space m) d → Prop) (F₀ : Flat (Space m) d) :
    (∑ H : Flat (Space m) n, Nat.card {G : Flat (Space n) d // p (pushFlat (chartMap H) (chartMap_injective H) G)}) =
    Nat.card {F : Flat (Space m) d // p F} * Nat.card {H : Flat (Space m) n // F₀.val ≤ H.val} := by
  classical
  calc
    _ = ∑ H : Flat (Space m) n, Nat.card {F : Flat (Space m) d // p F ∧ F.val ≤ H.val} := by
      apply Finset.sum_congr rfl
      intro H _
      let e := subflatEquiv (d := d) (chartMap H) (chartMap_injective H) H.val (chartMap_range H)
      apply Nat.card_congr
      exact ((e.subtypeEquiv (p := fun G ↦ p (pushFlat (chartMap H) (chartMap_injective H) G))
        (q := fun F ↦ p F.val) (fun _ ↦ Iff.rfl)).trans
        (Equiv.subtypeSubtypeEquivSubtypeInter _ p)).trans (Equiv.subtypeEquivRight (fun _ ↦ and_comm))
    _ = ∑ F : {F : Flat (Space m) d // p F}, Nat.card {H : Flat (Space m) n // F.val.val ≤ H.val} :=
      double_count_good (L := Flat (Space m) d) (R := Flat (Space m) n)
        (fun F H ↦ F.val ≤ H.val) p
    _ = ∑ _ : {F : Flat (Space m) d // p F}, Nat.card {H : Flat (Space m) n // F₀.val ≤ H.val} :=
      Finset.sum_congr rfl fun F _ ↦ card_containing_flats_eq n F.val F₀
    _ = _ := by simp [Nat.card_eq_fintype_card]

private theorem card_subtype_true (X : Type*) : Nat.card {_x : X // True} = Nat.card X :=
  Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ trivial)

/-- The two-stage sample has the uniform marginal on d-flats, for every event on those flats. -/
theorem uniform_flat_marginal {m n d : ℕ} (hd : d ≤ n) (hn : n ≤ m)
    (p : Flat (Space m) d → Prop) :
    (Nat.card {F // p F} : ℝ) / Nat.card (Flat (Space m) d) =
      (∑ H : Flat (Space m) n, (Nat.card {G : Flat (Space n) d // p (chartFlat H G)} : ℝ) /
        Nat.card (Flat (Space n) d)) / Nat.card (Flat (Space m) n) := by
  classical
  letI : Nonempty (Flat (Space m) n) := nonempty_flat hn
  letI : Nonempty (Flat (Space n) d) := nonempty_flat hd
  let F₀ := Classical.choice (nonempty_flat (hd.trans hn))
  let c := Nat.card {H : Flat (Space m) n // F₀.val ≤ H.val}
  let B := Nat.card (Flat (Space n) d)
  let D := Nat.card (Flat (Space m) d)
  let J := Nat.card (Flat (Space m) n)
  let good (H : Flat (Space m) n) := Nat.card {G : Flat (Space n) d // p (chartFlat H G)}
  let total := Nat.card {F // p F}
  have hgood : (∑ H, good H) = total * c := by
    exact sum_chart_counts (n := n) p F₀
  have hbal : B * J = D * c := by
    have h := sum_chart_counts (n := n) (fun _ ↦ True) F₀
    simp only [card_subtype_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card] at h
    exact (Nat.mul_comm B J).trans h
  have hpos : 0 < B * J := Nat.mul_pos Nat.card_pos Nat.card_pos
  have hc : (c : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_mul_pos_left (hbal ▸ hpos)).ne'
  change (total : ℝ) / D = (∑ H, (good H : ℝ) / B) / J
  have hsum : (∑ H, (good H : ℝ) / B) = (∑ H, (good H : ℝ)) / B := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  have hreal : (B : ℝ) * J = (D : ℝ) * c := by exact_mod_cast hbal
  rw [hsum, ← Nat.cast_sum, hgood, Nat.cast_mul, div_div, hreal, mul_div_mul_right _ _ hc]

/-- The mean density on the n-dimensional restrictions is the density in the ambient space. -/
theorem flatDensity_eq_average_restrictions {m n d : ℕ} (hd : d ≤ n) (hn : n ≤ m)
    (s : ℕ) (A : Set (Space m)) :
    flatDensity d s A = (∑ H : Flat (Space m) n, flatDensity d s (chartMap H ⁻¹' A)) /
      Nat.card (Flat (Space m) n) := by
  simpa only [flatDensity, chartFlat, pushFlat_ncard] using
    uniform_flat_marginal hd hn (fun F ↦ ((F.val : Set (Space m)) ∩ A).ncard = s)

/-- The finite maximum is non-increasing in ambient dimension throughout n ≥ d. -/
theorem lambdaFinite_antitone {d s n m : ℕ} (hd : d ≤ n) (hn : n ≤ m) :
    lambdaFinite m d s ≤ lambdaFinite n d s := by
  classical
  obtain ⟨A, hA⟩ := lambdaFinite_attained m d s
  rw [← hA, flatDensity_eq_average_restrictions hd hn]
  letI : Nonempty (Flat (Space m) n) := nonempty_flat hn
  apply (div_le_iff₀ (show 0 < (Nat.card (Flat (Space m) n) : ℝ) by exact_mod_cast Nat.card_pos)).mpr
  calc
    _ ≤ ∑ _ : Flat (Space m) n, lambdaFinite n d s :=
      Finset.sum_le_sum fun H _ ↦ flatDensity_le_lambdaFinite n d s (chartMap H ⁻¹' A)
    _ = _ := by simp [Nat.card_eq_fintype_card, mul_comm]

/-- The limiting statistic in §1 is a genuine limit of the finite maxima. -/
theorem tendsto_lambdaFinite (d s : ℕ) :
    Filter.Tendsto (fun n ↦ lambdaFinite n d s) Filter.atTop (nhds (lambda d s)) := by
  apply tendsto_nhds_limUnder
  let f := fun n ↦ lambdaFinite (max d n) d s
  have hanti : Antitone f := fun _ _ h ↦ lambdaFinite_antitone (le_max_left _ _) (max_le_max_left _ h)
  have hbelow : BddBelow (Set.range f) := by
    use 0
    rintro _ ⟨n, rfl⟩
    obtain ⟨A, hA⟩ := lambdaFinite_attained (max d n) d s
    change 0 ≤ lambdaFinite (max d n) d s
    rw [← hA, flatDensity]
    positivity
  refine ⟨_, (tendsto_atTop_ciInf hanti hbelow).congr' ?_⟩
  filter_upwards [Filter.eventually_ge_atTop d] with n hn
  simp [f, max_eq_right hn]

end AffineStats
