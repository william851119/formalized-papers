import ConvexHoles.ReflexWindowCertificate
import ConvexHoles.ReflexMarking
import ConvexHoles.ReflexWindowGeometry
import ConvexHoles.DoubleSectorSample

namespace ConvexHoles
open Finset Set ReflexWindow
open scoped Classical
noncomputable section

/-- The reflex case of the adjacent-double exclusion needed in Proposition
22. The internal ray is forward. The two outer vertices are on the right,
and either end of the pair can be the backward boundary. -/
theorem critical_reflex_adjacent_doubles {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (xinj : Set.InjOn (fun p : Space 2=>p 0) (A∪B : Finset _))
    (sep : ∀a∈A,∀b∈B,a 0<b 0) (many : 5≤B.card)
    (crit : CriticalSplit A B) (na : ¬ConvexPosition A) (outer : (outerIn B A).card=2)
    {c u m v : Space 2} (ca : c∈A) (ua : u∈A) (ma : m∈A) (va : v∈A)
    (forward : c 0<m 0) (one : 0<planarOrientation c u m)
    (two : 0<planarOrientation c m v) (reflex : 0<planarOrientation c v u)
    (clean₁ : ∀a∈A,a∈planarWedge c u m → a=c ∨ a=u ∨ a=m)
    (clean₂ : ∀a∈A,a∈planarWedge c m v → a=c ∨ a=m ∨ a=v)
    (two₁ : (B.filter (·∈planarWedge c u m)).card=2)
    (two₂ : (B.filter (·∈planarWedge c m v)).card=2) : (dividedHoles A B).Nonempty := by
  have uv : u≠v := by rintro rfl; simp at reflex
  obtain ⟨S⟩ := two_sector_sample gp xinj sep many ca ua ma va one two uv clean₁ clean₂ two₁ two₂
  have reverse : CriticalSplit B A := by
    intro x hx ex
    rw [Finset.union_comm B A] at hx ex
    exact (crit x hx ex).symm
  have dis : Disjoint B A := Finset.disjoint_left.mpr (fun x xb xa=>(sep x xa x xb).false)
  obtain ⟨mark,cases⟩ := mark_critical_core S.points (by rwa [Finset.union_comm]) reverse dis na outer sep S.left S.right
  let P := {S.points with marked:=mark}
  have apex : P.point 0=c := S.apex
  have first : P.point 1=u := S.first
  have middle : P.point 2=m := S.middle
  have last : P.point 3=v := S.last
  let z := P.point 8
  have zo : z∉planarWedge c u m ∪ planarWedge c m v := S.outside
  have off := mt (reflex_wedges one two reflex).mpr zo
  have side₁ : 0<planarOrientation c v z := by
    have neg : planarOrientation c z v<0 := lt_of_not_ge (fun h=>off (Or.inr h))
    rw [orientation_swap c z v]
    linarith
  have side₂ : 0<planarOrientation c z u := by
    have neg : planarOrientation c u z<0 := lt_of_not_ge (fun h=>off (Or.inl h))
    rw [orientation_swap c u z]
    linarith
  by_contra no
  apply ReflexWindow.Proof.refute
  refine ⟨P,S.sep,by simpa only [apex,middle] using forward,?_,cases,?_⟩
  · intro t ht
    change t∈(([(0,1,2),(0,2,3),(0,3,1),(0,3,8),(0,8,1)] : List (ℕ×ℕ×ℕ))++firstTwoTurns) at ht
    obtain head|tail := List.mem_append.mp ht
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at head
      rcases head with eq|eq|eq|eq|eq <;> subst t <;>
        simp only [turn,apex,first,middle,last,tripleSign,decide_eq_true_eq]
      exacts [one,two,reflex,side₁,side₂]
    · exact S.shape t tail
  · intro w k h lo hi safe pent
    apply no
    apply protected_cycle gp P S.onto S.sub S.left S.right w k h _ lo hi safe pent
    intro x xp good
    apply S.known x xp
    apply (reflex_wedges one two reflex).mpr
    cases h with
    | false =>
      change 0≤planarOrientation (P.point 3) (P.point 0) x at good
      rw [last,apex,orientation_cyclic v c x] at good
      exact Or.inr good
    | true =>
      change 0≤planarOrientation (P.point 0) (P.point 1) x at good
      rw [apex,first] at good
      exact Or.inl good

end
end ConvexHoles
