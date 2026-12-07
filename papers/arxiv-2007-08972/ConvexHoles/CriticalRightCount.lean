import ConvexHoles.LowerWindowMass
import ConvexHoles.ForwardWedgeMass
import ConvexHoles.OuterWedgeEnds
import ConvexHoles.CriticalWedgeTotals

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

theorem active_wedges_lt {A B : Finset (Space 2)} {c : Space 2}
    (ca : c∈A) (inner : c∉(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (sep : ∀a∈A,∀b∈B,a 0<b 0) (inj : Set.InjOn (fun x : Space 2=>x 0) (A:Set _)) :
    (forwardRays A c).card+1<A.card := by
  obtain ⟨u,ou,ul⟩ := exists_backward_outer ca inner sep inj
  let R := forwardRays A c
  have cR : c∉R := fun m=>(lt_irrefl _) (mem_filter.mp m).2
  have uR : u∉R := fun m=>ul.not_gt (mem_filter.mp m).2
  have cu : c≠u := fun e=>ul.ne (congrArg (fun x : Space 2=>x 0) e.symm)
  have cnt := card_le_card (insert_subset ca (insert_subset (mem_filter.mp ou).1 (show R⊆A from filter_subset ..)))
  simp only [card_insert_of_notMem uR,card_insert_of_notMem (show c∉insert u R by simp [cu,cR])] at cnt
  exact cnt

/-- Proposition 22 for at least five active wedges. The sole structural
run premise is the no-double-run assertion of Lemma 12. -/
theorem critical_right_count_long (sixFive : FiniteWedgeBound 6 5 false false)
    (sixFour : FiniteWedgeBound 6 4 true true) (fiveFive : FiniteWedgeBound 5 5 true false)
    {A B : Finset (Space 2)} {c : Space 2} (gp : GeneralPosition (A∪B)) (ca : c∈A)
    (sep : ∀a∈A,∀b∈B,a 0<b 0)
    (inj : Set.InjOn (fun x : Space 2=>x 0) ((A∪B : Finset _):Set _))
    (inner : c∉(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (last : ∀a∈A,a∉(convexHull ℝ (A:Set _)).extremePoints ℝ → a 0≤c 0)
    (crit : CriticalSplit A B) (na : ¬ConvexPosition A) (two : (outerIn B A).card=2)
    (leftSize : 6≤A.card) (rightSize : 5≤B.card) (none : ¬(dividedHoles A B).Nonempty)
    (room : 4≤(forwardRays A c).card) (three : ThreeWindowBound A B c)
    (pairs : NoDoubleRun (fun k=>(wedgeOccupants A B c k).card) ((forwardRays A c).card+1)) :
    B.card≤A.card := by
  let N := (forwardRays A c).card
  let w (i : ℕ) := (wedgeOccupants A B c i).card
  have ib := inj.mono (coe_subset.mpr (Finset.subset_union_right (s₁:=A) (s₂:=B)))
  have active := active_wedges_lt ca inner sep (inj.mono (coe_subset.mpr Finset.subset_union_left))
  obtain ⟨F⟩ := forward_order (generalPosition_subset gp Finset.subset_union_left) ca
  rw [←sum_wedge_occupants A B c]
  apply proposition_twenty_two_sum w (N+1) A.card leftSize active pairs
  intro i ir heavy
  have valid : i≤(forwardRays A c).card := Nat.le_of_lt_succ ir
  refine ⟨?_,?_,?_,?_⟩
  · intro j jr ji
    by_contra! hj
    exact ji (heavy_index_unique gp ca sep inj inner crit na two rightSize none
      (Nat.le_of_lt_succ jr) valid hj heavy)
  · intro near
    rw [min_eq_left (show 4≤N+1 by dsimp [N]; omega)]
    exact F.four_upper_mass sixFive fiveFive gp ca sep inj inner last crit na two rightSize none room near heavy
  · intro near
    dsimp only [N] at near ⊢
    rw [show (forwardRays A c).card+1-4=(forwardRays A c).card-3 by omega,
      show (forwardRays A c).card+1-((forwardRays A c).card-3)=4 by omega]
    exact four_lower_mass sixFive fiveFive gp ca sep inj inner last crit na two rightSize none room valid (by omega) heavy
  · intro lo hi
    dsimp only [N] at hi
    have left := F.four_window_mass sixFive sixFour gp ca sep ib none last three (i-4) (by omega)
      (⟨3,by decide⟩ : Fin 4) (by simpa only [show i-4+1+3=i by omega] using heavy)
    have right := F.four_window_mass sixFive sixFour gp ca sep ib none last three (i-1) (by omega)
      (⟨0,by decide⟩ : Fin 4) (by simpa only [Nat.add_zero,show i-1+1=i by omega] using heavy)
    exact ⟨by simpa only [show i-4+1=i-3 by omega] using left,
      by simpa only [show i-1+1=i by omega] using right⟩

end
end ConvexHoles
