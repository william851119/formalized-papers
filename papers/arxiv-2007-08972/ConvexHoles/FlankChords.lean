import ConvexHoles.FlankExtension
import ConvexHoles.CriticalFanOrder

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

private theorem turn_distinct {a b c : Space 2} (ori : 0<planarOrientation a b c) :
    a≠b ∧ a≠c ∧ b≠c := by
  refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> simp [planarOrientation,mul_comm] at ori

/-- The forward middle ray reaches an extreme vertex of the left polygon,
so it lies beyond the chord joining the other two rays of a convex window. -/
theorem outer_middle_turn {A : Finset (Space 2)} {c u m v : Space 2} (ca : c∈A)
    (ua : u∈A) (ma : m∈A) (va : v∈A) (extreme : m∈(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (one : 0<planarOrientation c u m) (two : 0<planarOrientation c m v)
    (whole : 0<planarOrientation c u v) : 0<planarOrientation u m v := by
  by_contra! neg
  have side : 0≤planarOrientation u v m := by rw [orientation_swap u m v]; linarith
  have inside := (mem_triangle_iff_sides whole).mpr
    ⟨one.le,side,by rw [orientation_cyclic v c m]; exact two.le⟩
  apply (extreme_iff_not_in_erase ma).mp extreme
  apply convexHull_mono (t:=(A.erase m:Set _)) _ inside
  intro x hx
  rcases hx with rfl|rfl|rfl
  exacts [mem_erase.mpr ⟨(turn_distinct one).2.1,ca⟩,mem_erase.mpr ⟨(turn_distinct one).2.2,ua⟩,
    mem_erase.mpr ⟨(turn_distinct two).2.2.symm,va⟩]

/-- In a clean left window, failure of the chord bound puts a right
vertex in the extension sector of the four left vertices. -/
theorem protected_chord {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (sep : ∀a∈A,∀b∈B,a 0<b 0) (no : ¬(dividedHoles A B).Nonempty)
    {u v m n z : Space 2} (ua : u∈A) (va : v∈A) (ma : m∈A) (na : n∈A) (zb : z∈B)
    (uvm : 0<planarOrientation u v m) (uvn : 0<planarOrientation u v n)
    (umn : 0<planarOrientation u m n) (vmn : 0<planarOrientation v m n)
    {W : Set (Space 2)} (cv : Convex ℝ W) (uw : u∈W) (vw : v∈W) (mw : m∈W) (nw : n∈W) (zw : z∈W)
    (clean : ∀a∈A,a∈W → a=u ∨ a=v ∨ a=m ∨ a=n)
    (uvz : 0<planarOrientation u v z) (unz : 0<planarOrientation u n z) :
    planarOrientation m n z<0 := by
  let Q : Finset (Space 2) := {u,v,m,n}
  obtain ⟨uv,um,vm⟩ := turn_distinct uvm
  obtain ⟨_,un,vn⟩ := turn_distinct uvn
  have mn := (turn_distinct umn).2.2
  have memQ (x : Space 2) : x∈Q ↔ x=u ∨ x=v ∨ x=m ∨ x=n := by simp [Q]
  have sub : Q⊆A := by intro x hx; rcases (memQ x).mp hx with rfl|rfl|rfl|rfl <;> assumption
  have qw : (Q:Set _)⊆W := by intro x hx; rcases (memQ x).mp hx with rfl|rfl|rfl|rfl <;> assumption
  have mz : m≠z := fun e=>(sep m ma z zb).ne (congrArg (fun a : Space 2=>a 0) e)
  have nz : n≠z := fun e=>(sep n na z zb).ne (congrArg (fun a : Space 2=>a 0) e)
  have area := orientation_nonzero gp (mem_union_left B ma) (mem_union_left B na) (mem_union_right A zb) mn mz nz
  apply lt_of_not_ge
  intro nonneg
  have pos : 0<planarOrientation m n z := nonneg.lt_of_ne area.symm
  have pos := convex_five_in_sector uvm uvn umn vmn ⟨uvz,unz,pos⟩
  apply no
  apply four_left_extension gp sep sub (by simp [Q,uv,um,un,vm,vn,mn]) cv qw
    (fun a aa aw=>(memQ a).mpr (clean a aa aw)) zb zw
  convert pos using 1
  ext x
  simp only [Q,Finset.mem_insert,Finset.mem_singleton]
  tauto

end
end ConvexHoles
