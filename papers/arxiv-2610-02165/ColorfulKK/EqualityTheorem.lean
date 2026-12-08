import ColorfulKK.QuotientPlane

namespace ColorfulKK
open CliquePowers Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)

/-- A balanced blowup of the parallel-class coloring of an affine plane.
Vertices outside the union of the blowup parts are isolated. -/
def Graph.BalancedPlaneBlowup : Prop :=
  ∃ (S : Finset (Finset V)) (Q : Graph (↥S) r), Q.PlaneColoring ∧
  ((S : Set (Finset V)).PairwiseDisjoint id) ∧
  (∀B∈S,B.Nonempty) ∧ (∀B∈S,∀D∈S,B.card=D.card) ∧
  (∀ (B D : ↥S),∀x∈B.val,∀y∈D.val,G.color x y=Q.color B D) ∧
  (∀x∉S.biUnion id,∀y,G.color x y=none)

/-- Theorem 1.4. Equality characterizes the balanced affine-plane blowups,
with arbitrary additional isolated vertices. -/
theorem theorem1_4 (hr : 3≤r) (positive : 0<(G.cliques 2).card)
    (equality : ((G.cliques 3).card:ℝ)=Real.sqrt (2*((r:ℝ)-2)/(9*r))*((G.cliques 2).card:ℝ)^(3/2:ℝ)) :
    G.BalancedPlaneBlowup := by
  let H : Triangle.Extremal G := ⟨positive,equality⟩
  let ne := Triangle.extremal_sample G hr H
  have Z := (Triangle.edge_state G hr H ne).1
  have E := Triangle.lemma6_1 G (Ordered.law ne) hr (G.uniform_symmetric ne) Z
  exact ⟨Triangle.parts G,Triangle.quotientGraph G,(Triangle.quotientGraph G).lemma6_4 (Triangle.quotient_counts G ne H E),
    Triangle.parts_disjoint G ne E,fun _ b=>Triangle.parts_inhabited G b,
    fun _ b _ d=>Triangle.parts_balanced G ne H E b d,
    fun B D _ hx _ hy=>(Triangle.quotient_color G ne H E B D hx hy).symm,
    fun _ off y=>Triangle.isolated_outside G ne H (hr:=hr) off y⟩

end
end ColorfulKK
