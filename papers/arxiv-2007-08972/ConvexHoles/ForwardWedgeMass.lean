import ConvexHoles.ForwardWedgeBlock

namespace ConvexHoles.ForwardOrder
open Finset
open scoped Classical
noncomputable section

/-- The four interior terms of the occupancy sequence have sum at most
three whenever one term is at least three. This gives the interior
windows used in Propositions 21 and 22. -/
theorem four_window_mass (five : FiniteWedgeBound 6 5 false false)
    (four : FiniteWedgeBound 6 4 true true) {A B : Finset (Space 2)} {c : Space 2}
    (F : ForwardOrder A c) (gp : GeneralPosition (A∪B)) (ca : c∈A)
    (sep : ∀a∈A,∀b∈B,a 0<b 0) (inj : Set.InjOn (fun x : Space 2=>x 0) (B:Set _))
    (none : ¬(dividedHoles A B).Nonempty)
    (last : ∀a∈A,a∉(convexHull ℝ (A:Set _)).extremePoints ℝ → a 0≤c 0)
    (three : ThreeWindowBound A B c) (s : ℕ) (fit : s+4<(forwardRays A c).card)
    (i : Fin 4) (triple : 3≤(wedgeOccupants A B c (s+1+i.val)).card) :
    (∑j∈range 4,(wedgeOccupants A B c (s+1+j)).card)≤3 := by
  let l : Fin (forwardRays A c).card := ⟨s,by omega⟩
  let h : Fin (forwardRays A c).card := ⟨s+4,fit⟩
  have lh : l<h := show s<s+4 from by omega
  let W := planarWedge c (F.ray h) (F.ray l)
  let L := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).toLinearMap
  obtain ⟨fan,parts⟩ := F.four_forward_fan gp ca sep s fit
  by_contra! many
  have mass : 4≤(B.filter (·∈W)).card := by
    rw [show (B.filter (·∈W)).card=_ from F.window_count gp ca sep lh]
    simpa [l,h] using (Nat.succ_le_of_lt many)
  have rayNe (j) : c≠F.ray j := fun eq=>(F.right j).ne (congrArg (fun p : Space 2=>p 0) eq)
  have neq : F.ray h≠F.ray l := fun eq=>(F.descending lh).ne (congrArg (raySlope c) eq)
  have cap := four_wedge_bound_of_three five four ca (F.mem_left h) (F.mem_left l) (rayNe h)
    (rayNe l) neq gp L sep inj none (by simpa [l,h] using F.left_window_card ca lh)
    (F.left_window_convex ca last lh) mass three fan i
  rw [parts i] at cap
  omega

end
end ConvexHoles.ForwardOrder
