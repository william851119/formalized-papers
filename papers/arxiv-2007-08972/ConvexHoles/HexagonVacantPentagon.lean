import ConvexHoles.HexagonAnnulus

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

theorem injective_of_turns {n : ℕ} (hn : 3≤n) {p : Fin n → Pt} (turns : PositiveTurns p) :
    Function.Injective p := by
  have diff (i j : Fin n) (ij : i<j) : p i≠p j := by
    intro eq
    have count : ({i,j}:Finset (Fin n)).card < (univ:Finset (Fin n)).card := by
      simp [ij.ne]; omega
    obtain ⟨k,_,other⟩ := exists_mem_notMem_of_card_lt_card count
    have ne : k≠i ∧ k≠j := by simpa using other
    rcases lt_or_gt_of_ne ne.1 with ki|ik
    · have bad := turns k i j ki ij
      simpa [eq] using bad
    rcases lt_or_gt_of_ne ne.2 with kj|jk
    · have bad := turns i k j ik kj
      simpa [eq] using bad
    · have bad := turns i j k ij jk
      simpa [eq,planarOrientation] using bad
  intro i j eq
  rcases lt_trichotomy i j with ij|same|ji
  · exact (diff i j ij eq).elim
  · exact same
  · exact (diff j i ji eq.symm).elim

private theorem middle_chord {u v w a c e : Pt} (uvw : 0<planarOrientation u v w)
    (h₁ : 0<planarOrientation u v a) (h₂ : 0<planarOrientation v w a)
    (fa : planarOrientation c e a=0)
    (neg : ∀x∈({u,v,w}:Set Pt),planarOrientation c e x<0) :
    0<planarOrientation u w a := by
  by_contra! low
  have last : 0≤planarOrientation w u a := by
    rw [orientation_cyclic w u a,orientation_swap u w a]
    linarith
  have inside := (mem_triangle_iff_sides uvw).mpr ⟨h₁.le,h₂.le,last⟩
  have sub : ({u,v,w}:Set Pt)⊆(orientationHeight c e) ⁻¹' Set.Iio 0 := by
    intro z hz
    change orientationHeight c e z<0
    simpa using neg z hz
  have bad : orientationHeight c e a<0 := convexHull_min sub ((convex_Iio _).affine_preimage _) inside
  simpa [fa] using bad

/-- Three consecutive outer vertices on the far side of a common inner
edge form an empty pentagon with its endpoints. A point in both extreme
angular sectors then gives an empty hexagon (Valtr, Observation 3). -/
theorem vacant_pentagon {V U : Finset Pt} (gp : GeneralPosition V) (island : IsIsland V U)
    {c e d u v w : Pt} (uc : u∈layer U) (vc : v∈layer U) (wc : w∈layer U)
    (cc : c∈core U) (ec : e∈core U) (dv : d∈V)
    (ce : ∀z∈core U,0≤planarOrientation c e z)
    (outside : ∀z∈({u,v,w}:Set Pt),planarOrientation c e z<0)
    (first : 0<planarOrientation u v c ∧ 0<planarOrientation u v e)
    (last : 0<planarOrientation v w c ∧ 0<planarOrientation v w e)
    (uvw : 0<planarOrientation u v w) (order : 0<planarOrientation c e d)
    (coneU : InCone d c e u) (coneW : InCone d c e w) :
    ∃H : Finset Pt,H.card=6 ∧ IsHole V H := by
  let p : Fin 5 → Pt := ![c,u,v,w,e]
  have front (x) (hx : x∈({u,v,w}:Set Pt)) : 0<planarOrientation c x e := by
    rw [orientation_swap]; exact neg_pos.mpr (outside x hx)
  have c₁ : 0<planarOrientation c u v := by rw [orientation_cyclic]; exact first.1
  have c₂ : 0<planarOrientation c v w := by rw [orientation_cyclic]; exact last.1
  have c₃ : 0<planarOrientation c u w := by
    rw [orientation_cyclic]
    exact middle_chord uvw first.1 last.1 (by simp) outside
  have e₃ := middle_chord uvw first.2 last.2 (by simp : planarOrientation c e e=0) outside
  have cu := front u (by simp)
  have cv := front v (by simp)
  have cw := front w (by simp)
  obtain ⟨_,ue⟩ := first
  obtain ⟨_,we⟩ := last
  have pos : PositiveTurns p := by
    intro i j k ij jk
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | (exfalso; revert jk ij; decide) | assumption
  let f : Fin 5 ↪ Pt := ⟨p,injective_of_turns (by decide) pos⟩
  let Q := univ.image f
  have vertices {x : Pt} : x∈Q ↔ x=c ∨ x=u ∨ x=v ∨ x=w ∨ x=e := by
    simp [Q,f,p,Fin.univ_succ,eq_comm,or_assoc]
  have sub : Q⊆U := by
    intro x hx
    rcases vertices.mp hx with rfl|rfl|rfl|rfl|rfl
    · exact (mem_sdiff.mp cc).1
    · exact (mem_filter.mp uc).1
    · exact (mem_filter.mp vc).1
    · exact (mem_filter.mp wc).1
    · exact (mem_sdiff.mp ec).1
  have convex := convex_of_positive_turns (by decide : 2≤5) f f.injective pos
  have clear : IsHole V Q := by
    refine ⟨sub.trans island.1,convex,Set.disjoint_left.mpr ?_⟩
    intro x xv xi
    have hull : convexHull ℝ (Q:Set Pt)⊆convexHull ℝ (U:Set Pt) := convexHull_mono (Finset.coe_subset.mpr sub)
    have corex : x∈core U := mem_sdiff.mpr ⟨island.2 x xv (hull (interior_subset xi)),fun h =>
      extreme_outside_interior (mem_filter.mp h).2 (interior_mono hull xi)⟩
    have nh (hx : x∈Q) := extreme_outside_interior (convex x hx) xi
    have xc : x≠c := fun h => nh (vertices.mpr (Or.inl h))
    have xe : x≠e := fun h => nh (vertices.mpr (by tauto))
    have neg : 0≤planarOrientation e c x := by
      apply hull_on_left _ (interior_subset xi)
      intro z hz
      rcases vertices.mp hz with rfl|rfl|rfl|rfl|rfl
      · simp
      · rw [orientation_cyclic]; exact cu.le
      · rw [orientation_cyclic]; exact cv.le
      · rw [orientation_cyclic]; exact cw.le
      · simp
    have nc : c≠e := by intro eq; simp [eq,planarOrientation] at order
    have nz := orientation_nonzero gp (island.1 (mem_sdiff.mp cc).1) (island.1 (mem_sdiff.mp ec).1) xv nc xc.symm xe.symm
    have plus := lt_of_le_of_ne (ce x corex) nz.symm
    rw [orientation_cyclic,orientation_swap c e x] at neg
    linarith
  apply six_hole_of_pentagon_sector gp f pos clear dv
  change 0<planarOrientation c u d ∧ 0<planarOrientation c e d ∧ 0<planarOrientation w e d
  exact ⟨orientation_cyclic d c u ▸ coneU.1,order,orientation_cyclic d w e ▸ coneW.2⟩

end
end ConvexHoles.Hexagon
