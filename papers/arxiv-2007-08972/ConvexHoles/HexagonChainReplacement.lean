import ConvexHoles.HexagonViewedChain
import ConvexHoles.HexagonChainVertex

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

def runVertices (n : ℕ) (B P : ℕ→Pt) : Finset Pt :=
  insert (B 0) (insert (B n) ((range n).image P))

theorem mem_runVertices {n : ℕ} {B P : ℕ→Pt} {z : Pt} :
    z∈runVertices n B P ↔ z=B 0 ∨ z=B n ∨ ∃i,i<n ∧ P i=z := by
  simp [runVertices]

theorem card_runVertices {n : ℕ} {B P : ℕ→Pt}
    (distinct : ∀i j,i<n → j<n → P i=P j → i=j)
    (endpoints : B 0≠B n) (inner : ∀i,i<n → B 0≠P i ∧ B n≠P i) :
    (runVertices n B P).card=n+2 := by
  let I := (range n).image P
  have count : I.card=n := by
    rw [show I=(range n).image P from rfl,card_image_of_injOn,card_range]
    intro a ha b hb eq; exact distinct _ _ (mem_range.mp ha) (mem_range.mp hb) eq
  have left : B 0∉I := by rintro hit; obtain ⟨i,hi,eq⟩ := mem_image.mp hit; exact (inner i (mem_range.mp hi)).1 eq.symm
  have right : B n∉I := by rintro hit; obtain ⟨i,hi,eq⟩ := mem_image.mp hit; exact (inner i (mem_range.mp hi)).2 eq.symm
  change (insert (B 0) (insert (B n) I)).card=_
  rw [card_insert_of_notMem (by simpa [endpoints] using left),card_insert_of_notMem right,count]

/-- The replacement polygon in Valtr's Lemma 2. The outer vertices
keep their original supporting lines. The first and last cap edges
support both endpoints and both end apices. Every interior apex keeps
a functional exposing it on the third convex layer. -/
theorem convex_run_replacement {n : ℕ} {B P : ℕ→Pt} (size : 2≤n) {A R K : Finset Pt}
    (outer : ConvexPosition A) (retained : R⊆A) (inner : ConvexPosition K)
    (pk : ∀i,i<n → P i∈K) (inside : (runVertices n B P:Set Pt)⊆convexHull ℝ (A:Set Pt))
    (bp : ∀i,i<n → B 0≠P i ∧ B n≠P i)
    (turn : ∀ i, 0 < i → i+1 < n → 0<planarOrientation (P (i-1)) (P i) (P (i+1)))
    (sides : ∀x,x∈R ∨ x=B 0 ∨ x=B n →
      (∀i j,i<j → j<n → 0<planarOrientation x (P i) (P j)) ∧
      (x≠B 0 → 0<planarOrientation x (B 0) (P 0)) ∧
      (x≠B n → 0<planarOrientation x (P (n-1)) (B n))) :
    ConvexPosition (R∪runVertices n B P) := by
  let S := R∪runVertices n B P
  have old (z) (hz : z∈S) : z∈R ∨ z=B 0 ∨ z=B n ∨ ∃i,i<n ∧ P i=z :=
    (mem_union.mp hz).imp_right mem_runVertices.mp
  have first (z) (hz : z∈S) (zu : z≠B 0) (zp : z≠P 0) : 0<orientationHeight (B 0) (P 0) z := by
    rw [orientationHeight_apply]
    rcases old z hz with r|u|w|⟨j,hj,rfl⟩
    · exact orientation_cyclic z (B 0) (P 0) ▸ (sides z (Or.inl r)).2.1 zu
    · exact (zu u).elim
    · exact orientation_cyclic z (B 0) (P 0) ▸ (sides z (Or.inr (Or.inr w))).2.1 zu
    · exact (sides (B 0) (Or.inr (Or.inl rfl))).1 0 j (Nat.pos_of_ne_zero (fun eq => zp (congrArg P eq))) hj
  have last (z) (hz : z∈S) (zp : z≠P (n-1)) (zv : z≠B n) : 0<orientationHeight (P (n-1)) (B n) z := by
    rw [orientationHeight_apply]
    rcases old z hz with r|u|w|⟨j,hj,rfl⟩
    · exact orientation_cyclic z (P (n-1)) (B n) ▸ (sides z (Or.inl r)).2.2 zv
    · exact orientation_cyclic z (P (n-1)) (B n) ▸ (sides z (Or.inr (Or.inl u))).2.2 zv
    · exact (zv w).elim
    · have diff : j≠n-1 := fun eq => zp (congrArg P eq)
      rw [orientation_cyclic]
      exact (sides (B n) (Or.inr (Or.inr rfl))).1 j (n-1) (by omega) (by omega)
  have doneLeft (z) (hz : z∈S) (left : z=B 0 ∨ z=P 0) :
      z∈(convexHull ℝ (S:Set Pt)).extremePoints ℝ := by
    rcases left with rfl|rfl
    · exact edge_vertex hz (bp 0 (by omega)).1 _ (by simp) (by simp) first
    · exact edge_vertex hz (bp 0 (by omega)).1.symm _ (by simp) (by simp) (fun t ht p u => first t ht u p)
  have doneRight (z) (hz : z∈S) (right : z=P (n-1) ∨ z=B n) :
      z∈(convexHull ℝ (S:Set Pt)).extremePoints ℝ := by
    rcases right with rfl|rfl
    · exact edge_vertex hz (bp (n-1) (by omega)).2.symm _ (by simp) (by simp) last
    · exact edge_vertex hz (bp (n-1) (by omega)).2 _ (by simp) (by simp) (fun t ht v p => last t ht p v)
  intro z hz
  rcases old z hz with r|u|v|⟨i,hi,rfl⟩
  · have hull : convexHull ℝ (S:Set Pt)⊆convexHull ℝ (A:Set Pt) := by
      apply convexHull_min _ (convex_convexHull ℝ _)
      intro x hx
      exact (mem_union.mp hx).elim (fun xr => subset_convexHull ℝ _ (retained xr)) (fun xn => inside xn)
    exact inter_extremePoints_subset_extremePoints_of_subset hull ⟨subset_convexHull ℝ _ hz,outer z (retained r)⟩
  · exact doneLeft _ hz (Or.inl u)
  · exact doneRight _ hz (Or.inr v)
  · by_cases start : i=0
    · exact doneLeft _ hz (Or.inr (congrArg P start))
    by_cases end_ : i=n-1
    · exact doneRight _ hz (Or.inl (congrArg P end_))
    apply chain_vertex inner (pk (i-1) (by omega)) (pk i hi) (pk (i+1) (by omega))
      hz (turn i (by omega) (by omega))
    intro x hx xk
    have obs : x∈R ∨ x=B 0 ∨ x=B n := by
      rcases old x hx with rr|uu|vv|⟨j,hj,rfl⟩
      exacts [Or.inl rr,Or.inr (Or.inl uu),Or.inr (Or.inr vv),(xk (pk _ hj)).elim]
    have pos := (sides x obs).1
    exact ⟨orientation_cyclic x (P (i-1)) (P i) ▸ pos _ _ (by omega) hi,
      orientation_cyclic x (P i) (P (i+1)) ▸ pos _ _ (by omega) (by omega)⟩

end
end ConvexHoles.Hexagon
