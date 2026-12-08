import ColorfulKK.AffinePlane

namespace ColorfulKK.Graph
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {r : ℕ} (G : Graph V r)

/-- Local descriptions of the slope lines used in the two constructions on
page 2. A point on a line gives exactly the same line in that direction. -/
structure LineModel : Prop where
  colors : 3≤r
  points : Fintype.card V=(r-1)^2
  complete : G.Complete
  size : ∀ x c,(G.line x c).card=r-1
  same : ∀ x c y,y∈G.line x c→G.line y c=G.line x c

theorem PlaneColoring.lineModel {G : Graph V r} (h : G.PlaneColoring) : G.LineModel := by
  refine ⟨h.colors,h.points,h.complete,fun x c=>h.size c _ (mem_image_of_mem _ (mem_univ x)),?_⟩
  intro x c y hy
  obtain ⟨l,_,uniq⟩ := h.parallel c y
  exact (uniq _ ⟨mem_image_of_mem _ (mem_univ y),G.mem_line.mpr (Or.inl rfl)⟩).trans
    (uniq _ ⟨mem_image_of_mem _ (mem_univ x),hy⟩).symm

theorem LineModel.rainbow_iff {G : Graph V r} (h : G.LineModel) {x y z : V} {c : Fin r} (xy : G.color x y=some c) :
    G.Rainbow x y z ↔ z∉G.line x c := by
  have ne : x≠y := by rintro rfl; simp [G.loopless] at xy
  have memY := G.mem_line.mpr (Or.inr xy)
  constructor
  · intro rb hz
    rcases G.mem_line.mp hz with rfl|hz
    · exact rb.2.1 rfl
    · exact rb.2.2.2.2.2.2.1 (xy.trans hz.symm)
  · intro off
    have xz : x≠z := by rintro rfl; exact off (G.mem_line.mpr (Or.inl rfl))
    have yz : y≠z := by rintro rfl; exact off memY
    refine ⟨ne,xz,yz,h.complete ne,h.complete xz,h.complete yz,?_,?_,?_⟩
    · intro eq
      exact off (G.mem_line.mpr (Or.inr (eq.symm.trans xy)))
    · intro eq
      exact off (h.same x c y memY ▸ G.mem_line.mpr (Or.inr (eq.symm.trans xy)))
    · intro eq
      have present := h.complete xz
      cases hc : G.color x z with
      | none => simp [hc] at present
      | some k =>
        have zX : z∈G.line x k := G.mem_line.mpr (Or.inr hc)
        have yZ : y∈G.line z k := G.mem_line.mpr (Or.inr ((G.symm z y).trans (eq.symm.trans hc)))
        rw [h.same x k z zX] at yZ
        have eqC : k=c := Option.some.inj (((G.mem_line.mp yZ).resolve_left ne.symm).symm.trans xy)
        exact off (eqC ▸ zX)

theorem LineModel.planeCounts {G : Graph V r} (h : G.LineModel) : G.PlaneCounts := by
  refine ⟨h.colors,h.points,h.complete,?_,?_⟩
  · intro x y c _
    have size := h.size x c
    rw [line,card_insert_of_notMem (G.self_off_neighbors x c)] at size
    omega
  · intro x y ne
    have pres := h.complete ne
    cases hc : G.color x y with
    | none => simp [hc] at pres
    | some c =>
      have sets : G.extensions x y=(G.line x c)ᶜ := by ext z; simp [extensions,h.rainbow_iff hc]
      rw [sets,card_compl,h.points,h.size]
      have hr := h.colors
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hr
      rw [show 3+a-1=a+2 by omega,show 3+a-2=a+1 by omega]
      exact Nat.sub_eq_of_eq_add (by ring)

end
end ColorfulKK.Graph
