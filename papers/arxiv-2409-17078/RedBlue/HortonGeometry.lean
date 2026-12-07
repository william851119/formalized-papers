import RedBlue.Basic

namespace RedBlue
open ConvexHoles Finset Set
open scoped Classical
noncomputable section

/-- Allow either vertical order of the two interleaved Horton halves. -/
def HortonHalves {m n : ℕ} (X : Fin m→Point) (Y : Fin n→Point) : Prop :=
  DeepBelow X Y ∨ DeepBelow Y X

theorem HortonHalves.swap {m n : ℕ} {X : Fin m→Point} {Y : Fin n→Point}
    (h : HortonHalves X Y) : HortonHalves Y X := h.symm

theorem HortonHalves.sign {m n : ℕ} {X : Fin m→Point} {Y : Fin n→Point}
    (h : HortonHalves X Y) :
    ∃ s : ℝ, (∀ i j, i<j → ∀ k, 0<s*planarOrientation (X i) (X j) (Y k)) ∧
      ∀ i j, i<j → ∀ k, s*planarOrientation (Y i) (Y j) (X k)<0 := by
  rcases h with low|high
  · exact ⟨1,by simpa [DeepBelow] using low⟩
  · exact ⟨-1,by simpa using high.2,by simpa using high.1⟩

private theorem signed_side (S : Finset Point) (s : ℝ) (u v z : Point)
    (ok : ∀ x∈S, 0≤s*planarOrientation u v x) (h : z∈convexHull ℝ (S : Set _)) :
    0≤s*planarOrientation u v z := by
  let f := s • orientationHeight u v
  have sub : (S : Set Point) ⊆ f ⁻¹' Ici 0 := by
    intro x hx
    change 0 ≤ s*orientationHeight u v x
    simpa using ok x hx
  have hz := convexHull_min sub (Convex.affine_preimage f (convex_Ici 0)) h
  change 0 ≤ s*orientationHeight u v z at hz
  simpa using hz

/-- Each consecutive pair in one Horton half spans an empty triangle with
every vertex of the other half. Only the index of an intruding vertex matters. -/
theorem consecutive_horton_clean {m n : ℕ} {X : Fin m→Point} {Y : Fin n→Point}
    (halves : HortonHalves X Y) (i j : Fin m) (next : j.val=i.val+1) (k : Fin n) :
    CleanIn (univ.image X ∪ univ.image Y) {X i,X j,Y k} := by
  obtain ⟨s,lower,upper⟩ := halves.sign
  let A : Finset Point := {X i,X j,Y k}
  have ij : i<j := by change i.val<j.val; omega
  have triangle := lower i j ij k
  intro z hz inside
  have right : 0 ≤ s * planarOrientation (X j) (Y k) z := by
    refine signed_side A s _ _ _ ?_ inside
    intro x hx
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · rw [←orientation_cyclic (X i) (X j) (Y k)]; exact triangle.le
    · simp
    · simp
  have leftSide : 0 ≤ s * planarOrientation (Y k) (X i) z := by
    refine signed_side A s _ _ _ ?_ inside
    intro x hx
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · simp
    · rw [orientation_cyclic (Y k) (X i) (X j)]; exact triangle.le
    · simp
  rcases mem_union.mp hz with x|y
  · obtain ⟨l,_,rfl⟩ := mem_image.mp x
    by_cases li : l=i
    · simp [li]
    by_cases lj : l=j
    · simp [lj]
    have outside : l < i ∨ j < l := by
      have hi : l.val≠i.val := fun e => li (Fin.ext e)
      have hj : l.val≠j.val := fun e => lj (Fin.ext e)
      change l.val < i.val ∨ j.val < l.val
      omega
    rcases outside with before|after
    · rw [orientation_cyclic (Y k) (X i) (X l),orientation_swap (X i) (Y k) (X l),
        orientation_cyclic (X i) (Y k) (X l),orientation_cyclic (Y k) (X l) (X i),mul_neg] at leftSide
      linarith [lower l i before k]
    · rw [orientation_swap (X j) (X l) (Y k),mul_neg] at right
      linarith [lower j l after k]
  · obtain ⟨l,_,rfl⟩ := mem_image.mp y
    rcases lt_trichotomy l k with before|same|after
    · rw [←orientation_cyclic (Y l) (Y k) (X i)] at leftSide
      exact (leftSide.not_gt (upper l k before i)).elim
    · simp [same]
    · rw [orientation_cyclic (X j) (Y k) (Y l)] at right
      exact (right.not_gt (upper k l after j)).elim

end
end RedBlue
