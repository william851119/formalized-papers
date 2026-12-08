import EdgeInducibility.LocalUnique
import EdgeInducibility.LocalDensity
import EdgeInducibility.Extrema

namespace EdgeInducibility
open Finset SimpleGraph Filter
open scoped Classical
noncomputable section
variable {V W : Type*}

/-- Place the ordinary graph on the positive ends of the local vertices. -/
def LocalGraph.plain (G : SimpleGraph V) : LocalGraph V where
  mult x y := if x.2=true ∧ y.2=true ∧ G.Adj x.1 y.1 then 1 else 0
  symm x y := by simp only [G.adj_comm x.1 y.1]; congr 1; apply propext; tauto
  loopless _ _ _ := by simp

/-- The graph obtained by attaching one leaf to every original vertex. -/
def corona (G : SimpleGraph V) := (LocalGraph.plain G).matched

namespace LocalGraph

def forget (H : LocalGraph W) : SimpleGraph W where
  Adj u v := ∃ i j,0<H.mult (u,i) (v,j)
  symm := ⟨fun u v ⟨i,j,h⟩=>⟨j,i,H.symm (u,i) (v,j) ▸ h⟩⟩
  loopless := ⟨fun v ⟨i,j,h⟩=>by rw [H.loopless] at h; omega⟩

theorem plain_simple (G : SimpleGraph V) : (plain G).SignedSimple := by
  intro x y; simp only [plain]; split <;> decide

@[simp] theorem plain_positive (G : SimpleGraph V) (u v : V) (i j : Bool) :
    0<(plain G).mult (u,i) (v,j) ↔ i=true ∧ j=true ∧ G.Adj u v := by
  change (0<(if i=true ∧ j=true ∧ G.Adj u v then 1 else 0)) ↔ _
  split <;> simp_all

theorem plain_acyclic (G : SimpleGraph V) : (plain G).Acyclic := by
  rintro ⟨k,v,o,a,edges,alt⟩
  have h := (plain_positive ..).mp (edges 0)
  have h' := (plain_positive ..).mp (edges (0+1))
  exact alt 0 (h.2.1.trans h'.1.symm)

theorem plain_copy_forgets [Fintype V] [Fintype W] (G : SimpleGraph V) (H : LocalGraph W) :
    (plain G).copySets H ⊆ EdgeInducibility.copySets G H.forget := by
  intro S h
  obtain ⟨e⟩ := mem_copySets.mp h
  apply (EdgeInducibility.mem_copySets ..).mpr
  refine ⟨{ toEquiv:=e.vertex, map_rel_iff':=?_ }⟩
  intro u v
  constructor
  · rintro ⟨i,j,edge⟩
    let a := (e.signs u).symm i
    let b := (e.signs v).symm j
    have hit : 0<(H.restrict S).mult (e.vertex u,e.signs u a) (e.vertex v,e.signs v b) := by
      simp only [a,b,Equiv.apply_symm_apply]
      exact edge
    rw [←e.preserves] at hit
    exact ((plain_positive ..).mp hit).2.2
  · intro edge
    refine ⟨e.signs u true,e.signs v true,?_⟩
    have hit := (plain_positive G u v true true).mpr ⟨rfl,rfl,edge⟩
    rw [e.preserves] at hit
    exact hit

theorem plain_copy_lifts [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    EdgeInducibility.copySets G H ⊆ (plain G).copySets (plain H) := by
  intro S h
  obtain ⟨e⟩ := (EdgeInducibility.mem_copySets ..).mp h
  refine mem_copySets.mpr ⟨⟨e.toEquiv,fun _=>Equiv.refl _,?_⟩⟩
  intro u v i j
  have iff : H.Adj (e u).val (e v).val ↔ G.Adj u v := e.map_rel_iff
  change (if i=true ∧ j=true ∧ G.Adj u v then 1 else 0) =
    (if i=true ∧ j=true ∧ H.Adj (e u).val (e v).val then 1 else 0)
  simp only [iff]

theorem plain_extremum [Fintype V] (G : SimpleGraph V) (n : ℕ) (a : Bool) :
    (plain G).extremum n a=vertexExtremum G n := by
  apply le_antisymm
  · obtain ⟨H,_,eq⟩ := (plain G).extremum_attained n a
    rw [←eq]
    exact (card_le_card (plain_copy_forgets G H)).trans (by simpa only [EdgeInducibility.copies,Fintype.card_fin] using copies_le_vertexExtremum G H.forget)
  · obtain ⟨H,eq⟩ := vertexExtremum_attained G n
    rw [←eq]
    exact (card_le_card (plain_copy_lifts G H)).trans ((plain G).count_le_extremum a (plain H) (fun _=>plain_acyclic H))

theorem plain_inducibility [Fintype V] (G : SimpleGraph V) (a : Bool) :
    (plain G).inducibility a=vertexInducibility G := by simp only [inducibility,plain_extremum,vertexInducibility]

end LocalGraph
end
end EdgeInducibility
