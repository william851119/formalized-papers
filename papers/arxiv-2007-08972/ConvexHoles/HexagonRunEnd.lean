import ConvexHoles.HexagonCap

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

/-- The convex-quadrilateral case at one end of a run. The two outer
vertices are on the exposed side of the edge from v to the next apex q.
Observation 1 supplies the empty pentagon, which extends to a six-hole. -/
theorem convex_end_hexagon {V A T : Finset Pt} (gp : GeneralPosition V) (av : A⊆V)
    (outer : ConvexPosition A) {u v p q : Pt} (qv : q∈V)
    (uvp : 0<planarOrientation u v p) (uvq : 0<planarOrientation u v q)
    (uqp : 0<planarOrientation u q p) (vqp : 0<planarOrientation v q p)
    (hole : IsHole V ({v,p,u}:Finset Pt)) (inside : ({v,p,u,q}:Set Pt)⊆convexHull ℝ (A:Set Pt))
    (support : ∀z∈Valtr.extra V A,0≤planarOrientation u v z)
    (chosen : T⊆A.filter (·∈threeSector v p u)) (two : T.card=2)
    (far : ∀x∈T,0<planarOrientation v q x) : ∃H : Finset Pt,H.card=6 ∧ IsHole V H := by
  let G : Finset Pt := {v,p,u}
  let K := insert q (G∪T)
  have vpu : 0<planarOrientation v p u := orientation_cyclic u v p ▸ uvp
  have puv : 0<planarOrientation p u v := orientation_cyclic v p u ▸ vpu
  have qpu : 0<planarOrientation q p u := orientation_cyclic u q p ▸ uqp
  have qpv : 0<planarOrientation q p v := orientation_cyclic v q p ▸ vqp
  have vqu : 0<planarOrientation v q u := orientation_cyclic u v q ▸ uvq
  have puq : 0<planarOrientation p u q := orientation_cyclic q p u ▸ qpu
  have tA := chosen.trans (filter_subset ..)
  have sec {x} (hx : x∈T) := (mem_filter.mp (chosen hx)).2
  have chain {x} (hx : x∈T) : 0<planarOrientation q p x := by
    have pxv : 0<planarOrientation p x v := orientation_cyclic v p x ▸ (sec hx).1
    have h : planarOrientation p u v*planarOrientation q p x =
        planarOrientation p x v*planarOrientation q p u + planarOrientation p u x*planarOrientation q p v := by
      unfold planarOrientation; ring
    exact pos_of_mul_pos_right (h.symm ▸ add_pos (mul_pos pxv qpu) (mul_pos (sec hx).2.2 qpv)) puv.le
  have gin : ({v,p,u}:Set Pt)⊆convexHull ℝ (A:Set Pt) := fun z hz =>
    inside (by simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz ⊢; tauto)
  obtain ⟨size,empty⟩ := attach_sector_vertices gp av outer vpu hole gin support chosen
  have hull : convexHull ℝ (K:Set Pt)⊆convexHull ℝ (A:Set Pt) := by
    apply convexHull_min _ (convex_convexHull ℝ _)
    intro z hz
    change z∈insert q (G∪T) at hz
    rcases mem_insert.mp hz with rfl|more
    · exact inside (by simp)
    rcases mem_union.mp more with old|new
    · exact gin (by simpa [G] using old)
    · exact subset_convexHull ℝ _ (tA new)
  have nonzero {a b c : Pt} (pos : 0<planarOrientation a b c) : a≠b ∧ a≠c ∧ b≠c := by
    refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> simp [planarOrientation,mul_comm] at pos
  have vertex {a b : Pt} (aK : a∈K) (ab : a≠b)
      (edge : ∀z∈K,z≠a → z≠b → 0<planarOrientation a b z) :
      a∈(convexHull ℝ (K:Set Pt)).extremePoints ℝ := by
    exact edge_vertex aK ab (orientationHeight a b) (by simp) (by simp) (fun z h e f => by simpa using edge z h e f)
  have splitK {z} (hz : z∈K) : z=q ∨ z=v ∨ z=p ∨ z=u ∨ z∈T := by
    simpa [K,G,or_assoc] using hz
  have cv : ConvexPosition K := by
    intro a ha
    rcases splitK ha with e|e|e|e|aT
    · subst a
      apply vertex ha (nonzero qpu).1
      intro z hz nq np
      rcases splitK hz with rfl|rfl|rfl|rfl|t
      exacts [(nq rfl).elim,qpv,(np rfl).elim,qpu,chain t]
    · subst a
      apply vertex ha (nonzero vqp).1
      intro z hz nv nq
      rcases splitK hz with rfl|rfl|rfl|rfl|t
      exacts [(nq rfl).elim,(nv rfl).elim,vqp,vqu,far z t]
    · subst a
      apply vertex ha (nonzero puv).1
      intro z hz np nu
      rcases splitK hz with rfl|rfl|rfl|rfl|t
      exacts [puq,puv,(np rfl).elim,(nu rfl).elim,(sec t).2.2]
    · subst a
      apply edge_vertex ha (nonzero puv).1.symm (orientationHeight p u) (by simp) (by simp)
      intro z hz nu np
      rw [orientationHeight_apply]
      rcases splitK hz with rfl|rfl|rfl|rfl|t
      exacts [puq,puv,(np rfl).elim,(nu rfl).elim,(sec t).2.2]
    · exact inter_extremePoints_subset_extremePoints_of_subset hull ⟨subset_convexHull ℝ _ ha,outer a (tA aT)⟩
  have out : q∉G∪T := by
    intro hit
    rcases mem_union.mp hit with old|new
    · have e : q=v ∨ q=p ∨ q=u := by simpa [G] using old
      exact e.elim (nonzero vqp).1.symm (fun v => v.elim (nonzero qpu).1 (nonzero qpu).2.1)
    · have nz := far q new
      simpa using nz
  obtain ⟨y,_,outside,genuine,_⟩ := extend_hole gp empty qv out cv
  exact ⟨_,by rw [card_insert_of_notMem outside,size,two],genuine⟩

end
end ConvexHoles.Hexagon
