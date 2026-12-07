import ConvexHoles.IndexedFlankChord
import ConvexHoles.DoubleRunQuad

namespace ConvexHoles.ForwardOrder
open Finset
open scoped Classical
noncomputable section

/-- Claim 12.2 in the actual fan. The first double sector determines
both right vertices, ordered by their horizontal coordinates, and the
next two forward rays determine the other two vertices. -/
theorem initial_double_quad {A B : Finset (Space 2)} {c : Space 2} (F : ForwardOrder A c)
    (gp : GeneralPosition (A∪B)) (sep : ∀a∈A,∀b∈B,a 0<b 0) (no : ¬(dividedHoles A B).Nonempty)
    (xinj : Set.InjOn (fun p : Space 2=>p 0) (A∪B:Finset _)) (ca : c∈A)
    (inner : c∉(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (outer : ∀a∈A,c 0<a 0 → a∈(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (three : 3≤(forwardRays A c).card) {m u : Fin (forwardRays A c).card}
    (step : u.val=m.val+1) (two : (wedgeOccupants A B c m.val).card=2) :
    ∃p q : Space 2,wedgeOccupants A B c m.val={p,q} ∧ q 0<p 0 ∧
      0<planarOrientation p q (F.ray m) ∧ 0<planarOrientation p q (F.ray u) ∧
      0<planarOrientation p (F.ray m) (F.ray u) ∧ 0<planarOrientation q (F.ray m) (F.ray u) := by
  have clear (a) (aa : a∈A) (ne : a≠c) : a 0≠c 0 := fun e=>ne (xinj (mem_union_left B aa) (mem_union_left B ca) e)
  obtain ⟨_,h,_,window⟩ := F.adjacent_primitives gp ca sep inner clear m
  let D := wedgeOccupants A B c m.val
  obtain ⟨x,y,xy,points⟩ := card_eq_two.mp two
  have xm : x∈D := by simp [D,points]
  have ym : y∈D := by simp [D,points]
  have distinct : x 0≠y 0 := fun eq=>xy (xinj (mem_union_right A (mem_filter.mp xm).1) (mem_union_right A (mem_filter.mp ym).1) eq)
  obtain ⟨p,q,eq,lt⟩ : ∃p q : Space 2,D={p,q} ∧ q 0<p 0 := by
    rcases lt_or_gt_of_ne distinct with lt|gt
    · exact ⟨y,x,points.trans (Finset.pair_comm ..),lt⟩
    · exact ⟨x,y,points,gt⟩
  have pm : p∈D := by simp [eq]
  have qm : q∈D := by simp [eq]
  have info {z} (zm : z∈D) :
      z∈B ∧ z∈planarWedge c (F.ray m) h ∧ 0<planarOrientation (F.ray m) (F.ray u) z := by
    obtain ⟨zb,idx⟩ := mem_filter.mp zm
    have w : z∈B.filter (·∈planarWedge c (F.ray m) h) := window.right ▸ zm
    have chord := F.upper_index_chord gp sep no ca clear outer three step zb idx
    refine ⟨zb,(mem_filter.mp w).2,?_⟩
    rw [orientation_cyclic (F.ray m) (F.ray u) z,orientation_swap (F.ray u) (F.ray m) z]
    linarith
  obtain ⟨pb,pw,pc⟩ := info pm
  obtain ⟨qb,qw,qc⟩ := info qm
  refine ⟨p,q,eq,lt,double_run_initial_quad gp no sep ca window.last window.first (F.mem_left u) pb qb
    window.positive window.clean qw pw ?_ lt pc qc⟩
  intro z zb zw
  have zm : z∈D := by
    change z∈wedgeOccupants A B c m.val
    rw [window.right]
    exact mem_filter.mpr ⟨zb,zw⟩
  rw [eq] at zm
  rcases mem_insert.mp zm with rfl|other
  · exact lt.le
  · exact (mem_singleton.mp other) ▸ le_rfl

end
end ConvexHoles.ForwardOrder
