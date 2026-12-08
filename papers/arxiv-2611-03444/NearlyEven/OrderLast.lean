import NearlyEven.Instance

namespace NearlyEven.Scan
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

private def position (A : Finset V) (v : V) : ℕ :=
  ((Fintype.equivFin V) v).val + if v∈A then Fintype.card V else 0

/-- Order the original vertices first and the reserved terminal segment last. -/
@[implicit_reducible] def orderLast (A : Finset V) : LinearOrder V := LinearOrder.lift' (position A) (by
  intro v w eq
  have vlt := ((Fintype.equivFin V) v).isLt
  have wlt := ((Fintype.equivFin V) w).isLt
  apply (Fintype.equivFin V).injective
  apply Fin.ext
  by_cases hv : v∈A <;> by_cases hw : w∈A <;> simp [position,hv,hw] at eq <;> omega)

theorem orderLast_before (A : Finset V) {u v : V} (hu : u∉A) (hv : v∈A) :
    @LT.lt V (orderLast A).toLT u v := by
  change position A u<position A v
  simp only [position,if_neg hu,if_pos hv,add_zero]
  have := ((Fintype.equivFin V) u).isLt
  omega

end
end NearlyEven.Scan
