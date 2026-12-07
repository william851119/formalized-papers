import ConvexHoles.HexagonReflection

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

/-- The coordinate reflection preserves membership in the closed triangle,
with the first edge reversed. -/
theorem mirrored_triangle {p a b c : Pt} :
    mirror p∈convexHull ℝ ({mirror b,mirror a,mirror c}:Set Pt) ↔
      p∈convexHull ℝ ({a,b,c}:Set Pt) := by
  rw [Set.insert_comm (mirror b) (mirror a)]
  simpa [reflected] using (mem_reflected_hull (x:=p) (A:={a,b,c}))

/-- A selected apex remains an admissible apex of the appropriately
reversed fan edge after reflecting the entire configuration. -/
theorem mirrored_apex {n : ℕ} [NeZero n] {V U : Finset Pt} {B : Fin n ↪ Pt}
    {d p : Pt} {i : Fin n} (spec : IsFanApex V U B d i p) :
    IsFanApex (reflected V) (reflected U) (mirroredList B) (mirror d) (successor i).rev (mirror p) := by
  obtain ⟨layer,tri,hole⟩ := spec
  have first : mirroredList B (successor i).rev=mirror (B (successor i)) := by simp [mirroredList]
  have last : mirroredList B (successor (successor i).rev)=mirror (B i) := by rw [successor_rev]; simp [mirroredList]
  refine ⟨by rwa [reflected_core,reflected_layer,mem_reflected],?_,?_⟩
  · unfold fanTriangle at tri ⊢
    rw [first,last,Set.pair_comm (mirror (B (successor i))) (mirror (B i))]
    have tr := (mem_reflected_hull (x:=p) (A:={d,B i,B (successor i)})).mpr (by simpa using tri)
    simpa [reflected] using tr
  · rw [first,last,Finset.insert_comm (mirror (B (successor i))) (mirror (B i))]
    simpa [reflected] using mirrored_hole.mpr hole

/-- The three-sector's actual outer vertices are carried bijectively to
the reversed three-sector under the coordinate reflection. -/
theorem mirrored_sector (A : Finset Pt) (a p c : Pt) :
    (reflected A).filter (·∈threeSector (mirror c) (mirror p) (mirror a))=
      reflected (A.filter (·∈threeSector a p c)) := by
  ext y
  obtain ⟨x,rfl⟩ := mirror.surjective y
  simp only [mem_filter,mem_reflected,threeSector,Set.mem_setOf_eq,mirror_orient,
    orientation_cyclic x p c,orientation_cyclic x a c,orientation_cyclic x a p]
  tauto

end
end ConvexHoles.Hexagon
