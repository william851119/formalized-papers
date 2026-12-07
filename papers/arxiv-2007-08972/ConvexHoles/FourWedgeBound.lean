import ConvexHoles.FourSectorFan
import ConvexHoles.ThreeWedgeBound

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- Lemma 18(ii) for the indexed primitive sectors of a convex window.
A three-point sector saturates a three-sector subwindow by part (i),
leaving only two occupied sectors. The six-versus-five test then applies
to the first five right points. -/
theorem four_wedge_bound_of_three
    (five : FiniteWedgeBound 6 5 false false) (four : FiniteWedgeBound 6 4 true true)
    {A B : Finset (Space 2)} {c a b : Space 2} (ca : c∈A) (aa : a∈A) (ba : b∈A)
    (ac : c≠a) (bc : c≠b) (ab : a≠b)
    (gp : GeneralPosition (A∪B)) (L : Space 2 →ₗ[ℝ] ℝ)
    (sep : ∀a∈A,∀b∈B,L a<L b) (inj : Set.InjOn L (B : Set _))
    (none : ¬(dividedHoles A B).Nonempty)
    (size : (A.filter (·∈planarWedge c a b)).card=6)
    (convex : ConvexPosition (A.filter (·∈planarWedge c a b)))
    (fourRight : 4≤(B.filter (·∈planarWedge c a b)).card)
    (three : ThreeWindowBound A B c) (fan : FourSectorFan A B c (planarWedge c a b))
    (i : Fin 4) : (B.filter (·∈planarWedge c (fan.ray i.castSucc) (fan.ray i.succ))).card≤2 := by
  let W := planarWedge c a b
  let C := A.filter (·∈W)
  let D := B.filter (·∈W)
  let J (j : Fin 4) := planarWedge c (fan.ray j.castSucc) (fan.ray j.succ)
  let S (j : Fin 4) := B.filter (·∈J j)
  have cs : C⊆A := filter_subset ..
  have csize : C.card=6 := size
  have ds : D⊆B := filter_subset ..
  have gpC := generalPosition_subset gp (union_subset_union cs ds)
  have separate (x) (xa : x∈C) (y) (yb : y∈D) := sep x (cs xa) y (ds yb)
  have noD : ¬(dividedHoles C D).Nonempty := fun hit=>none (hit.mono
    (divided_holes_convex_restriction A B W (convex_planarWedge ..)))
  have apex : c∈C := mem_filter.mpr ⟨ca,(wedge_vertices ..).1⟩
  have rayIn (j) : fan.ray j∈C := mem_filter.mpr ⟨fan.ray_mem j,fan.ray_inside j⟩
  have cap {T : Finset (Space 2)} (bound : WedgeConclusion C T false) (j : Fin 4) :
      (T.filter (·∈J j)).card≤2 :=
    bound c apex _ (rayIn _) _ (rayIn _) (fan.ray_ne _).symm (fan.ray_ne _).symm
      (fan.ray.injective.ne Fin.castSucc_lt_succ.ne) (fun x hx => fan.clean j x (cs hx)) (by simp)
  have cuts (j : Fin 4) : D.filter (·∈J j)=S j := by
    ext x
    simp only [S,D,mem_filter]
    exact ⟨fun ⟨⟨xb,_⟩,xj⟩=>⟨xb,xj⟩,fun ⟨xb,xj⟩=>⟨⟨xb,fan.inside j xj⟩,xj⟩⟩
  by_cases small : D.card=4
  · have cone : AllInVertexCone C D c :=
      ⟨a,mem_filter.mpr ⟨aa,(wedge_vertices ..).2.1⟩,b,mem_filter.mpr ⟨ba,(wedge_vertices ..).2.2⟩,
        ac,bc,ab,fun x hx=>(mem_union.mp hx).elim (fun m=>(mem_filter.mp m).2) (fun m=>(mem_filter.mp m).2)⟩
    have rule := geometric_wedge_from_finite C D gpC true true (by rw [csize,small]; exact four)
      (fun _=>convex) (card_pos.mp (by omega)) L separate noD c (fan.ray i.castSucc) (fan.ray i.succ)
      apex (rayIn _) (rayIn _) (fan.ray_ne _).symm (fan.ray_ne _).symm
      (fan.ray.injective.ne Fin.castSucc_lt_succ.ne) (fun x hx => fan.clean i x (cs hx)) (fun _=>cone)
    change (S i).card≤2
    rw [←cuts i]
    exact rule
  by_contra! triple
  change 3≤(S i).card at triple
  have many : 5≤D.card := by change 4≤D.card at fourRight; omega
  obtain ⟨l,h,j,span,lo,hi,other⟩ : ∃ l h : Fin 5,∃ j : Fin 4,l.val+3=h.val ∧
      l ≤ i.castSucc ∧ i.succ≤h ∧ ∀k : Fin 4,k≠j → l≤k.castSucc ∧ k.succ≤h := by
    fin_cases i
    · exact ⟨0,3,3,by decide⟩
    · exact ⟨0,3,3,by decide⟩
    · exact ⟨0,3,3,by decide⟩
    · exact ⟨1,4,0,by decide⟩
  let U := planarWedge c (fan.ray l) (fan.ray h)
  let K := B.filter (·∈U)
  have smaller : U⊆W := planarWedge_subset_of_endpoints (fan.ray_inside l) (fan.ray_inside h)
  have subA : A.filter (·∈U) ⊆ C :=
    fun x hx=>mem_filter.mpr ⟨(mem_filter.mp hx).1,smaller (mem_filter.mp hx).2⟩
  have cv : ConvexPosition (A.filter (·∈U)) := by
    intro x hx
    exact inter_extremePoints_subset_extremePoints_of_subset (convexHull_mono (𝕜:=ℝ) (Finset.coe_subset.mpr subA))
      ⟨subset_convexHull ℝ _ hx,convex x (subA hx)⟩
  have big : (S i)⊆K := fun x hx=>mem_filter.mpr ⟨(mem_filter.mp hx).1,fan.between l h i lo hi (mem_filter.mp hx).2⟩
  have same : S i=K := by
    apply eq_of_subset_of_card_le big
    by_contra! more
    have nt : l<h := by change l.val<h.val; omega
    have bad := three _ (fan.ray_mem l) _ (fan.ray_mem h) _ (fan.ray_mem _) _ (fan.ray_mem _)
      (fan.ray_ne _).symm (fan.ray_ne _).symm (fan.ray.injective.ne nt.ne)
      (fan.ray_ne _).symm (fan.ray_ne _).symm (fan.ray.injective.ne Fin.castSucc_lt_succ.ne)
      (fan.between l h i lo hi) (fan.clean i) (fan.side_size l h span) cv (by change 4≤K.card; omega)
    change (S i).card≤2 at bad
    omega
  have cover : D ⊆ S i∪S j := by
    intro x xd
    have xb := ds xd
    obtain ⟨k,hit,_⟩ := fan.partition x xb (mem_filter.mp xd).2
    by_cases eq : k=j
    · subst k
      exact mem_union_right _ (mem_filter.mpr ⟨xb,hit⟩)
    · obtain ⟨q,r⟩ := other k eq
      exact mem_union_left _ (same ▸ mem_filter.mpr ⟨xb,fan.between l h k q r hit⟩)
  obtain ⟨t,fiveF,keep⟩ := initial_right_cut C D L separate (inj.mono ds) 5 (by decide) many
  let F := D.filter (fun b=>L b≤t)
  have fd : F⊆D := filter_subset ..
  have rule : WedgeConclusion C F false :=
    abh_sixteen_of_certificate five C F (generalPosition_subset gpC (union_subset_union_right fd)) size fiveF L
      (fun x hx y hy=>separate x hx y (fd hy)) (fun hit=>noD (hit.mono keep))
  have included : F ⊆ F.filter (·∈J i) ∪ F.filter (·∈J j) := by
    intro x xf
    exact (mem_union.mp (cover (fd xf))).elim
      (fun xi=>mem_union_left _ (mem_filter.mpr ⟨xf,(mem_filter.mp xi).2⟩))
      (fun xj=>mem_union_right _ (mem_filter.mpr ⟨xf,(mem_filter.mp xj).2⟩))
  have r := card_le_card included
  have s := card_union_le (F.filter (·∈J i)) (F.filter (·∈J j))
  have lo := cap rule i
  have hi := cap rule j
  change F.card=5 at fiveF
  omega

end
end ConvexHoles
