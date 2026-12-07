import ConvexHoles.CriticalSectorWindows

namespace ConvexHoles.CriticalSector
open Finset Set
open scoped Classical
noncomputable section
variable {A B : Finset (Space 2)} {c : Space 2} {F : FanOrder A B c}

/-- A triple and a point in a different active sector cannot fit into a
convex three-sector or four-sector window, by the two parts of Lemma 18. -/
theorem FanLabel.exclude_window (G : FanLabel F) (five : FiniteWedgeBound 6 5 false false)
    (four : FiniteWedgeBound 6 4 true true) (gp : GeneralPosition (A∪B)) (ca : c∈A)
    (sep : ∀a∈A,∀b∈B,a 0<b 0) (inj : Set.InjOn (fun p : Space 2=>p 0) (B:Set _))
    (none : ¬(dividedHoles A B).Nonempty) (three : ThreeWindowBound A B c)
    {i : ℕ} {p q : Space 2} (pm : p∈wedgeOccupants A B c i) (qb : q∈B)
    (away : wedgeIndex A c q≠i) (heavy : 3≤(wedgeOccupants A B c i).card)
    {s d : ℕ} (width : d=3 ∨ d=4) (fit : s+d<(A.erase c).card)
    (proper : 0<s ∨ s+d+1<(A.erase c).card)
    (pr : s<F.rank p ∧ F.rank p≤s+d) (qr : s<F.rank q ∧ F.rank q≤s+d) : False := by
  let n := (A.erase c).card
  let l : Fin n := ⟨s,by omega⟩
  let h : Fin n := ⟨s+d,fit⟩
  let a : Fin n := ⟨F.rank p-1,by omega⟩
  let b : Fin n := ⟨F.rank p,by omega⟩
  have lh : l<h := show s<s+d by omega
  have ab : a<b := show F.rank p-1<F.rank p by omega
  have abNext : a.val+1=b.val := by dsimp [a,b]; omega
  have dr : Disjoint A B := Finset.disjoint_left.mpr (fun x xa xb=>(sep x xa x xb).false)
  have proper' : 0<a.val ∨ b.val+1<(A.erase c).card := by dsimp [a,b]; omega
  let T := wedgeOccupants A B c i
  let W := planarWedge c (G.ray l) (G.ray h)
  let J := planarWedge c (G.ray a) (G.ray b)
  have Jsub : J⊆W := G.inside lh proper (show s≤F.rank p-1 by omega) ab.le pr.2
  have tm : T⊆B.filter (·∈J) := by
    intro x xt
    obtain ⟨xb,xi⟩ := mem_filter.mp xt
    obtain ⟨k,one,two⟩ := F.rank_gap gp ca sep xb (mem_filter.mp pm).1
    rw [xi,(mem_filter.mp pm).2] at two
    have rank : F.rank x=F.rank p := by omega
    apply mem_filter.mpr ⟨xb,(G.right_iff ca dr ab proper' xb).mpr ?_⟩
    change F.rank p-1<F.rank x ∧ F.rank x≤F.rank p
    omega
  have hit : q∈B.filter (·∈W) := mem_filter.mpr ⟨qb,(G.right_iff ca dr lh proper qb).mpr qr⟩
  have many := card_le_card (insert_subset hit (show T⊆B.filter (·∈W) from fun x xt=>
    mem_filter.mpr ⟨(mem_filter.mp (tm xt)).1,Jsub (mem_filter.mp (tm xt)).2⟩))
  have outside : q∉T := fun m=>away (mem_filter.mp m).2
  rw [card_insert_of_notMem outside] at many
  change 3≤T.card at heavy
  have mass : 4≤(B.filter (·∈W)).card := by omega
  have triple := heavy.trans (card_le_card tm)
  have count := G.left_count ca lh proper
  change (A.filter (·∈W)).card=s+d-s+2 at count
  have convex := G.left_convex lh proper
  have rayNe (x y : Fin n) (lt : x<y) : G.ray x≠G.ray y := G.injective.ne lt.ne
  rcases width with rfl|rfl
  · have bound := three _ (G.ray_a l) _ (G.ray_a h) _ (G.ray_a a) _ (G.ray_a b)
      (G.ray_ne l).symm (G.ray_ne h).symm (rayNe l h lh) (G.ray_ne a).symm (G.ray_ne b).symm (rayNe a b ab)
      Jsub (G.clean abNext proper') (show (A.filter (·∈W)).card=5 by omega) convex mass
    exact (show ¬3≤2 by decide) (triple.trans bound)
  · obtain ⟨fan,vals⟩ := G.four_fan ca dr s fit (by omega)
    let j : Fin 4 := ⟨F.rank p-s-1,by omega⟩
    obtain ⟨ea,eb⟩ := vals j
    have ja : fan.ray j.castSucc=G.ray a := ea.trans (congrArg G.ray (Fin.ext (by dsimp [a,j]; omega)))
    have jb : fan.ray j.succ=G.ray b := eb.trans (congrArg G.ray (Fin.ext (by dsimp [b,j]; omega)))
    let L := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).toLinearMap
    have bound := four_wedge_bound_of_three five four ca (G.ray_a l) (G.ray_a h)
      (G.ray_ne l).symm (G.ray_ne h).symm (rayNe l h lh) gp L sep inj none
      (show (A.filter (·∈W)).card=6 by omega) convex mass three fan j
    rw [ja,jb] at bound
    exact (show ¬3≤2 by decide) (triple.trans bound)

theorem fit_window {n r t d : ℕ} (large : d+2≤n) (len : 0<d)
    (hr : 0<r ∧ r<n) (ht : 0<t ∧ t<n) (rt : r<t+d ∧ t<r+d) :
    ∃s,s+d<n ∧ (0<s ∨ s+d+1<n) ∧
      (s<r ∧ r≤s+d) ∧ (s<t ∧ t≤s+d) := by
  refine ⟨min (min r t-1) (n-d-1),?_⟩
  omega

end
end ConvexHoles.CriticalSector
