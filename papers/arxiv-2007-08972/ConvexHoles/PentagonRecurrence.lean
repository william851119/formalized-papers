import ConvexHoles.PentagonPartition
import ConvexHoles.PentagonArithmetic
import ConvexHoles.PlanarCrossing

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section


/-- The source's geometric recursion, retaining the actual monochromatic
and divided counts among the disjoint islands. -/
theorem pentagon_recurrence (structural : DividedPentagon) :
    PentagonRecurrence (fun t => leastHoleCount 2 5 (2^t)) := by
  intro t r hr ht
  obtain ⟨V,sz,gp,attain⟩ := leastHoleCount_attained (d:=2) (by decide) 5 (2^(t+1))
  obtain ⟨X,Y,inj,ind⟩ := exists_planar_pencil V
  have nc : 2^t≤V.card := by rw [sz,pow_succ]; omega
  let z := orderLevel V (pow_pos (by decide) t) nc X
  obtain ⟨v,hv,eq⟩ := orderLevel_mem V (pow_pos (by decide) t) nc X
  let A := V.filter (fun x => X x≤z)
  let B := V\A
  have ca : A.card=2^t := uniqueLevel_card V _ nc X v (fun x hx h => inj hx hv (h.trans eq.symm))
  have sub : A⊆V := filter_subset ..
  have cb : B.card=2^t := by
    change (V\A).card=_
    rw [card_sdiff_of_subset sub,ca,sz,pow_succ]
    omega
  have ab : A∪B=V := union_sdiff_of_subset sub
  have sep : ∀a∈A,∀b∈B,X a<X b := by
    intro a av b bv
    apply (mem_filter.mp av).2.trans_lt
    exact lt_of_not_ge fun low => (mem_sdiff.mp bv).2 (mem_filter.mpr ⟨(mem_sdiff.mp bv).1,low⟩)
  have qa : GeneralPosition (A∪B) := ab ▸ gp
  have steps : (2^t/r)*r≤2^t := Nat.div_mul_le_self _ _
  obtain ⟨j,k,count,convex,mixed⟩ := balanced_island_counts structural hr X Y ind (2^t/r) A B qa sep
    (ca ▸ steps) (cb ▸ steps)
  have add := separated_holes_sum X sep
  have la := leastHoleCount_le 5 (generalPosition_subset gp sub)
  have lb := leastHoleCount_le 5 (generalPosition_subset gp (show B⊆V from sdiff_subset))
  rw [ca] at la
  rw [cb] at lb
  rw [ab,attain] at add convex
  refine ⟨j,k,count,convex,?_⟩
  change 2*leastHoleCount 2 5 (2^t)+k ≤ leastHoleCount 2 5 (2^(t+1))
  omega

end
end ConvexHoles
