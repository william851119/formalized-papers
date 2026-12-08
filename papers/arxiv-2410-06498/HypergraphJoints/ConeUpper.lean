import HypergraphJoints.ConeAxes

namespace HypergraphJoints.Cone
open Finset Real TightJoints.SetTheory.Projected
open scoped Classical
noncomputable section
variable {d r : ℕ} {V : Type} [Fintype V]

/-- The specialization of 1.12 used in Section 5. -/
def SimpleBound : Prop := ∀{d r : ℕ} (H : Pattern d r) (P : Type) (L : Fin r→Type)
    [Fintype P] [∀i,Fintype (L i)] (_ : Pattern.Configuration ℝ H P L)
    (w : H.Edge→ℝ), H.Covers w → 0<d →
    (Fintype.card P:ℝ)≤H.jointConstant w*∏i,(Fintype.card (L i):ℝ)^(H.subtotal w i)

theorem proper_bound (simple : SimpleBound) (S : Axis.Axes d r) (hd : 0<d)
    (w : Fin r→ℝ) (hw : S.pattern.Covers (S.weights w)) (t : ℕ) (G : Finset (Finset V)) :
    ((supports (edgeSet S) t G).card:ℝ)≤S.pattern.jointConstant (S.weights w)*(G.card:ℝ)^(∑i,w i) := by
  let eN := nodes (V:=V) (d:=d) (K:=ℝ) ((Fin.valEmbedding.trans (Infinite.natEmbedding ℝ)))
  let C := configuration S G t eN.2 hd
  have upper := simple S.pattern _ _ C _ hw hd
  simp only [Fintype.card_coe,S.subtotal] at upper
  apply upper.trans
  apply mul_le_mul_of_nonneg_left _ (S.pattern.constant_pos hw).le
  have nn (i) : 0≤w i := S.subtotal w i ▸ S.pattern.subtotal_nonneg hw i
  rw [rpow_sum_of_nonneg (Nat.cast_nonneg _) (fun i _=>nn i)]
  apply prod_le_prod (fun _ _=>rpow_nonneg (Nat.cast_nonneg _) _)
  intro i _
  exact rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_filter_le ..)) (nn i)

theorem empty_host {H : Finset (Finset (Fin d))} (noiso : NoIsolates H) (hd : 0<d) (t : ℕ) :
    supports H t (∅ : Finset (Finset V))=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro D h
  obtain ⟨_,_,inc⟩:=mem_supports.mp h
  obtain ⟨e,he,_⟩:=noiso ⟨0,hd⟩
  exact notMem_empty _ (inc e he)

/-- The constant depends on H and the chosen fractional cover. It works
simultaneously for every number of cone vertices. -/
theorem upper_of_cover (simple : SimpleBound) {H : Finset (Finset (Fin d))} (noiso : NoIsolates H)
    (hd : 0<d) {w : H→ℝ} (hw : Cover H w) :
    ∃C:ℝ,0<C ∧ ∀(t : ℕ) (V : Type) [Fintype V] (G : Finset (Finset V)),
      ((supports H t G).card:ℝ)≤C*(G.card:ℝ)^(∑e,w e) := by
  by_cases full : univ∈H
  · refine ⟨1,zero_lt_one,?_⟩
    intro t V _ G
    rw [one_mul]
    by_cases live : G.Nonempty
    · apply (Nat.cast_le.mpr (full_edge_bound full t G)).trans
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le
        (Nat.one_le_cast.mpr (card_pos.mpr live)) (one_le_total_cover H hw hd)
    · rw [not_nonempty_iff_eq_empty.mp live,empty_host noiso hd]
      simp only [card_empty,Nat.cast_zero]
      exact rpow_nonneg le_rfl _
  · let S := axes H full
    let W := properWeight H w
    have covers := axis_cover H full hw
    refine ⟨S.pattern.jointConstant (S.weights W),S.pattern.constant_pos covers,?_⟩
    intro t V _ G
    by_cases live : G.Nonempty
    · have bound := proper_bound simple S hd W covers t G
      rw [show edgeSet S=H.erase ∅ from edgeSet_axes H full] at bound
      apply (Nat.cast_le.mpr (card_le_card (supports_antitone (erase_subset ∅ H) t G))).trans
      apply bound.trans
      exact mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (card_pos.mpr live)) (properWeight_sum H hw))
        (S.pattern.constant_pos covers).le
    · rw [not_nonempty_iff_eq_empty.mp live,empty_host noiso hd]
      simp only [card_empty,Nat.cast_zero]
      exact mul_nonneg (S.pattern.constant_pos covers).le (rpow_nonneg le_rfl _)

end
end HypergraphJoints.Cone
