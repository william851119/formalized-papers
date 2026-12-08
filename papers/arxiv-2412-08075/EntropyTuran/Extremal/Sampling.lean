import EntropyTuran.Extremal.Basic

namespace EntropyTuran.Extremal
open Finset Function CliquePowers Spectral
open scoped Classical
noncomputable section

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-- The graph induced by a sample. Different sample positions may receive the same vertex. -/
def pullback (B : Finset (Finset V)) (k : ℕ) (x : U → V) : Finset (Finset U) :=
  ((univ : Finset U).powersetCard k).filter (fun E => E.image x ∈ B)

omit [DecidableEq U] [Fintype V] in
theorem pullback_uniform (B : Finset (Finset V)) (k : ℕ) (x : U → V) : Uniform (pullback B k x) k :=
  fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2

omit [DecidableEq U] [Fintype V] in
theorem pullback_hom (B : Finset (Finset V)) (k : ℕ) (x : U → V) : Hom (pullback B k x) B :=
  ⟨x,fun _ h => (mem_filter.mp h).2⟩

omit [DecidableEq V] in
theorem product_total (w : V → ℝ) (ht : ∑ v,w v=1) : (∑ x : U → V, ∏ i,w (x i))=1 := by
  rw [←Fintype.prod_sum]
  simp [ht]

omit [DecidableEq V] in
theorem sample_marginal (S : Finset U) (w : V → ℝ) (ht : ∑ v,w v=1) (f : (↥S → V) → ℝ) :
    (∑ x : U → V, (∏ i,w (x i))*f (fun a => x a.val)) = ∑ y : ↥S → V,(∏ a,w (y a))*f y := by
  let split := Equiv.piEquivPiSubtypeProd (fun i : U => i ∈ S) (fun _ => V)
  let val (p : (↥S → V) × ({i : U // i ∉ S} → V)) :=
    ((∏ a,w (p.1 a))*f p.1)*(∏ b,w (p.2 b))
  calc
    _ = ∑ x : U → V,val (split x) := by
      apply sum_congr rfl
      intro x _
      rw [←Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S) (fun i => w (x i))]
      rw [show Subtype.fintype (fun i => i ∈ S) = Finset.Subtype.fintype S from Subsingleton.elim ..]
      change ((∏ i : ↥S,w (x i.val))*(∏ i : {i : U // i ∉ S},w (x i.val)))*f _ =
        ((∏ i : ↥S,w (x i.val))*f _)*(∏ i : {i : U // i ∉ S},w (x i.val))
      exact mul_right_comm ..
    _ = ∑ p,val p := split.sum_comp val
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro y _
      dsimp only [val]
      rw [←mul_sum,product_total (U:={i : U // i ∉ S}) w ht,mul_one]

private theorem tuple_exists {B : Finset (Finset V)} {k : ℕ} (hu : Uniform B k) (y : Fin k → V)
    (edge : univ.image y ∈ B) : ∃s : Ordered B k, Ordered.tuple s=y := by
  have card : (univ.image y).card = (univ : Finset (Fin k)).card := by simpa using hu _ edge
  have inj := (Set.injOn_univ.mp (by simpa using (card_image_iff.mp card)))
  let f : Fin k ↪ V := ⟨y,inj⟩
  let o := Ordered.ofEmbedding f
  have same : o.1.val=univ.image y := rfl
  refine ⟨⟨⟨o.1.val,same ▸ edge⟩,o.2⟩,rfl⟩

private theorem tuple_indicator {B : Finset (Finset V)} {k : ℕ} (hu : Uniform B k) (y : Fin k → V) :
    (if univ.image y ∈ B then (1:ℝ) else 0) = ∑s : Ordered B k, if Ordered.tuple s=y then 1 else 0 := by
  by_cases h : univ.image y ∈ B
  · obtain ⟨s,rfl⟩ := tuple_exists hu y h
    simp [h,Ordered.tuple_distinguishes.eq_iff]
  · have no (s : Ordered B k) : Ordered.tuple s ≠ y := by
      rintro rfl
      exact h (s.vertices ▸ s.1.property)
    simp [h,no]

private theorem event_mass {B : Finset (Finset V)} {k : ℕ} (hu : Uniform B k) (w : V → ℝ) :
    (∑ y : Fin k → V,(∏ i,w (y i))*(if univ.image y ∈ B then 1 else 0))=polynomial B k w := by
  simp_rw [tuple_indicator hu,mul_sum]
  rw [sum_comm]
  simp [polynomial,monomial,mul_ite]

/-- Each k-subset of the sample is an edge with probability equal to the
weighted ordered-edge polynomial. -/
theorem sample_edge {B : Finset (Finset V)} {k : ℕ} (hu : Uniform B k) (w : V → ℝ) (ht : ∑ v,w v=1)
    {S : Finset U} (size : S.card=k) :
    (∑ x : U → V,(∏ i,w (x i))*(if S.image x ∈ B then 1 else 0))=polynomial B k w := by
  let e := (S.equivFinOfCardEq size).symm
  let f (y : ↥S → V) : ℝ := if univ.image y ∈ B then 1 else 0
  have h (x : U → V) : univ.image (fun a : ↥S => x a.val) = S.image x := by ext v; simp
  simp_rw [←h]
  rw [sample_marginal S w ht f]
  let eqv := e.arrowCongr (Equiv.refl V)
  have ran (y : Fin k → V) : univ.image (eqv y) = univ.image y := by
    ext v
    simp only [mem_image,mem_univ,true_and]
    exact ⟨fun ⟨i,hi⟩=>⟨e.symm i,hi⟩,fun ⟨i,hi⟩=>⟨e i,by simpa [eqv] using hi⟩⟩
  rw [←eqv.sum_comp (fun y => (∏ a,w (y a))*f y)]
  calc
    _ = ∑ y : Fin k → V,(∏ i,w (y i))*(if univ.image y ∈ B then 1 else 0) := by
      apply sum_congr rfl
      intro y _
      have prod := e.symm.prod_comp (fun i => w (y i))
      simp only [f,ran]
      rw [show (∏ a,w (eqv y a)) = ∏ i,w (y i) from prod]
    _ = _ := event_mass hu w

end
end EntropyTuran.Extremal
