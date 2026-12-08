import HypergraphJoints.ConeCopies
import HypergraphJoints.JointBounds

namespace HypergraphJoints.Cone
open Finset Module Function TightJoints.SetTheory.Projected
open scoped Classical
noncomputable section
variable {V K : Type*} [Fintype V] [DecidableEq V] [Field K] {r d : ℕ}

def edgeSet (S : Axis.Axes d r) := univ.image S.coords
def edgeFamily (G : Finset (Finset V)) (a : ℕ) := G.filter (fun E=>E.card=a)

def configuration (S : Axis.Axes d r) (G : Finset (Finset V)) (t : ℕ) {e : V ↪ K}
    (N : Nodes e d) (hd : 0<d) :
    Pattern.Configuration K S.pattern (supports (edgeSet S) t G)
      (fun i=>↥(edgeFamily G ((S.coords i).card+t))) where
  point P := point N P.val
  point_injective := (point_injective N hd).comp Subtype.val_injective
  flat i l := vertexFlat (r:=d+t) N l.val
  flat_nonempty _ _ := AffineSubspace.mk'_nonempty ..
  flat_dimension i l := by
    have size := (mem_filter.mp l.property).2
    rw [flat_dimension _ _ hd (by omega)]
    change d+t-l.val.card=d-(S.coords i).card
    omega
  joint P := by
    obtain ⟨σ,p_eq,inc⟩:=mem_supports.mp P.property
    let u : Fin d ↪ V := Embedding.inl.trans σ
    have inside (j) : u j∈P.val := p_eq ▸ mem_map_of_mem σ (mem_univ (Sum.inl j))
    let label (i : Fin r) := (coneEdge t (S.coords i)).map σ
    have face (i) : label i ∈ edgeFamily G ((S.coords i).card+t) :=
      mem_filter.mpr ⟨inc _ (mem_image_of_mem _ (mem_univ i)),by simp [label]⟩
    refine ⟨fun a=>⟨label a.1,face a.1⟩,chart N P.val u inside,chart_zero ..,?_⟩
    intro a
    have sub : label a.1⊆P.val := p_eq ▸ map_subset_map.mpr (subset_univ _)
    have missing (j) (h : j∉S.coords a.1) : u j∉label a.1 := by
      simpa [u,label,coneEdge] using h
    have size := support_card P.property
    change vertexFlat (r:=d+t) N (label a.1)=_
    rw [S.edge_eq,←size]
    exact chart_flat N hd P.val u inside (S.coords a.1) _ sub missing
      (by simp [label,size]; omega)

end
end HypergraphJoints.Cone
