import ConvexHoles.BalancedCut
import Mathlib.Analysis.Convex.Strict

namespace ConvexHoles
open Finset
open scoped Classical Topology
noncomputable section

/-- An extreme point in positive dimension cannot be an ambient interior point. -/
theorem extreme_outside_interior {d : ℕ} [NeZero d] {T : Set (Space d)} {p : Space d}
    (ext : p∈T.extremePoints ℝ) : p∉interior T := by
  intro inside
  obtain ⟨δ,pos,ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp inside)
  let v := EuclideanSpace.single (0 : Fin d) (δ/2)
  have normv : ‖v‖=δ/2 := by simp [v,Real.norm_eq_abs,abs_of_nonneg pos.le]
  have a : p+v∈T := ball (by rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,normv]; linarith)
  have b : p-v∈T := ball (by rw [Metric.mem_ball,dist_eq_norm,sub_sub_cancel_left,norm_neg,normv]; linarith)
  have mid : p∈openSegment ℝ (p+v) (p-v) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    module
  have eq := ext.2 a b mid
  have zero : v=0 := add_left_cancel (eq.trans (add_zero p).symm)
  simp [zero] at normv
  linarith

theorem holes_of_convex_position (V : Finset (Space 2)) (cv : ConvexPosition V) (l : ℕ) :
    V.powersetCard l ⊆ holes V l := by
  intro A h
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
  have mono := convexHull_mono (𝕜:=ℝ) (Finset.coe_subset.mpr sub)
  refine mem_holes.mpr ⟨sz,sub,?_,Set.disjoint_left.mpr ?_⟩
  · intro x hx
    exact inter_extremePoints_subset_extremePoints_of_subset mono ⟨subset_convexHull ℝ _ hx,cv x (sub hx)⟩
  · intro x hx int_
    exact extreme_outside_interior (cv x hx) (interior_mono mono int_)

def dividedHoles (A B : Finset (Space 2)) :=
  (holes (A∪B) 5).filter (fun H => (H∩A).Nonempty ∧ (H∩B).Nonempty)

/-- Structural Theorem 2 of Aichholzer et al., in the two strictly separated
halfplanes with both colors in nonconvex position. -/
def DividedPentagon : Prop := ∀ (A B : Finset (Space 2)),GeneralPosition (A∪B) →
  (∃ L : Space 2 →ₗ[ℝ] ℝ,∀a∈A,∀b∈B,L a<L b) → 5≤A.card → 5≤B.card →
  ¬ConvexPosition A → ¬ConvexPosition B → (dividedHoles A B).Nonempty

private theorem disjoint_holeFamilies {A B : Finset (Space 2)} (dis : Disjoint A B) :
    Disjoint (holes A 5) (holes B 5) := by
  apply Finset.disjoint_left.mpr
  intro H ha hb
  obtain ⟨sz,asub,_⟩ := mem_holes.mp ha
  obtain ⟨_,bsub,_⟩ := mem_holes.mp hb
  obtain ⟨x,xh⟩ := Finset.card_pos.mp (show 0<H.card by omega)
  exact Finset.disjoint_left.mp dis (asub xh) (bsub xh)

theorem separated_holes_sum {A B : Finset (Space 2)} (L : Space 2 →ₗ[ℝ] ℝ)
    (sep : ∀a∈A,∀b∈B,L a<L b) :
    (holes A 5).card+(holes B 5).card+(dividedHoles A B).card ≤ (holes (A∪B) 5).card := by
  have ha : holes A 5 ⊆ holes (A∪B) 5 := holes_of_separation Finset.subset_union_left L
    (fun a av b hv out => sep a av b ((mem_union.mp hv).resolve_left out)) 5
  have hb : holes B 5 ⊆ holes (A∪B) 5 := holes_of_separation Finset.subset_union_right (-L)
    (fun b bv a hv out => neg_lt_neg (sep a ((mem_union.mp hv).resolve_right out) b bv)) 5
  have dis : Disjoint A B := Finset.disjoint_left.mpr (fun x av bv => (sep x av x bv).false)
  have d₁ := disjoint_holeFamilies dis
  have d₂ : Disjoint (holes A 5 ∪ holes B 5) (dividedHoles A B) := by
    apply Finset.disjoint_left.mpr
    intro H h hmix
    obtain ⟨_,⟨a,ax⟩,⟨b,bx⟩⟩ := mem_filter.mp hmix
    rcases mem_union.mp h with ha'|hb'
    · exact Finset.disjoint_left.mp dis ((mem_holes.mp ha').2.1 (mem_inter.mp bx).1) (mem_inter.mp bx).2
    · exact Finset.disjoint_left.mp dis (mem_inter.mp ax).2 ((mem_holes.mp hb').2.1 (mem_inter.mp ax).1)
  rw [←card_union_of_disjoint d₁,←card_union_of_disjoint d₂]
  exact card_le_card (union_subset (union_subset ha hb) (filter_subset ..))

end
end ConvexHoles
