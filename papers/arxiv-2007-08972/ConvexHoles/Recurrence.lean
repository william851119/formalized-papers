import ConvexHoles.ProjectionCount
import ConvexHoles.PivotChart

namespace ConvexHoles

/-- Section 3, after clearing the denominator. The ceiling of n/2 is (n+1)/2 in ℕ. -/
theorem hole_count_recurrence {d : ℕ} (hd : 0<d) (l n : ℕ) :
    (n+1)*leastHoleCount d l ((n+1)/2) ≤ (l+1)*leastHoleCount (d+1) (l+1) (n+1) := by
  apply recurrence_from_marked
  intro V gp p hp
  obtain ⟨φ,pivot,larger,inj,gproj⟩ := projection_chart hd hp gp
  exact marked_holes_of_chart hp φ pivot larger inj gproj l

end ConvexHoles
