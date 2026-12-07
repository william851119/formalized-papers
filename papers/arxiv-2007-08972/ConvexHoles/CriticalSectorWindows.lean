import ConvexHoles.CriticalSectorLabels
import ConvexHoles.FourWedgeBound

namespace ConvexHoles.CriticalSector.FanLabel
open Finset
open scoped Classical
noncomputable section
variable {A B : Finset (Space 2)} {c : Space 2} {F : FanOrder A B c} (G : FanLabel F)

theorem injective : Function.Injective G.ray := fun _ _ h=>G.point.injective (Subtype.ext h)
theorem ray_a (i) : G.ray i∈A := (mem_erase.mp (G.ray_mem i)).2
theorem ray_ne (i) : G.ray i≠c := (mem_erase.mp (G.ray_mem i)).1

theorem ray_window {l h : Fin (A.erase c).card} (lt : l<h) (proper : 0<l.val ∨ h.val+1<(A.erase c).card) (j : Fin (A.erase c).card) :
    G.ray j∈planarWedge c (G.ray l) (G.ray h) ↔ l≤j ∧ j≤h := by
  rw [F.interval _ (G.ray_config l) _ (G.ray_config h) (G.mono lt) (G.short lt proper) _ (G.ray_config j)]
  exact and_congr G.mono.le_iff_le G.mono.le_iff_le

theorem left_window (ca : c∈A) {l h : Fin (A.erase c).card} (lt : l<h) (proper : 0<l.val ∨ h.val+1<(A.erase c).card) :
    A.filter (·∈planarWedge c (G.ray l) (G.ray h))=
      insert c ((Icc l h).map (G.point.toEmbedding.trans (Function.Embedding.subtype _))) := by
  ext p
  constructor
  · intro m
    obtain ⟨pa,w⟩ := mem_filter.mp m
    by_cases pc : p=c
    · exact mem_insert.mpr (.inl pc)
    let j := G.point.symm ⟨p,mem_erase.mpr ⟨pc,pa⟩⟩
    have val : G.ray j=p := congrArg Subtype.val (G.point.apply_symm_apply _)
    exact mem_insert_of_mem (mem_map.mpr ⟨j,mem_Icc.mpr ((G.ray_window lt proper j).mp (val ▸ w)),val⟩)
  · intro m
    rcases mem_insert.mp m with rfl|inside
    · exact mem_filter.mpr ⟨ca,(wedge_vertices ..).1⟩
    obtain ⟨j,jm,rfl⟩ := mem_map.mp inside
    exact mem_filter.mpr ⟨G.ray_a j,(G.ray_window lt proper j).mpr (mem_Icc.mp jm)⟩

theorem left_count (ca : c∈A) {l h : Fin (A.erase c).card} (lt : l<h) (proper : 0<l.val ∨ h.val+1<(A.erase c).card) :
    (A.filter (·∈planarWedge c (G.ray l) (G.ray h))).card=h.val-l.val+2 := by
  rw [G.left_window ca lt proper,card_insert_of_notMem,card_map,Fin.card_Icc]
  · change l.val<h.val at lt
    omega
  · rintro m
    obtain ⟨j,_,eq⟩ := mem_map.mp m
    exact G.ray_ne j eq

theorem clean {l h : Fin (A.erase c).card} (next : l.val+1=h.val) (proper : 0<l.val ∨ h.val+1<(A.erase c).card)
    (x) (xa : x∈A) (w : x∈planarWedge c (G.ray l) (G.ray h)) : x=c ∨ x=G.ray l ∨ x=G.ray h := by
  by_cases xc : x=c
  · exact .inl xc
  let j := G.point.symm ⟨x,mem_erase.mpr ⟨xc,xa⟩⟩
  have val : G.ray j=x := congrArg Subtype.val (G.point.apply_symm_apply _)
  have lh : l<h := show l.val<h.val by omega
  obtain ⟨lj,jh⟩ := (G.ray_window lh proper j).mp (val ▸ w)
  change l.val≤j.val at lj
  change j.val≤h.val at jh
  rcases show j.val=l.val ∨ j.val=h.val by omega with eq|eq
  exacts [.inr (.inl (val.symm.trans (congrArg G.ray (Fin.ext eq)))),.inr (.inr (val.symm.trans (congrArg G.ray (Fin.ext eq))))]

theorem inside {l h p q : Fin (A.erase c).card} (lt : l<h) (proper : 0<l.val ∨ h.val+1<(A.erase c).card)
    (lp : l≤p) (pq : p≤q) (qh : q≤h) :
    planarWedge c (G.ray p) (G.ray q) ⊆ planarWedge c (G.ray l) (G.ray h) :=
  planarWedge_subset_of_endpoints ((G.ray_window lt proper p).mpr ⟨lp,pq.trans qh⟩)
    ((G.ray_window lt proper q).mpr ⟨lp.trans pq,qh⟩)

theorem left_convex {l h : Fin (A.erase c).card} (lt : l<h) (proper : 0<l.val ∨ h.val+1<(A.erase c).card) :
    ConvexPosition (A.filter (·∈planarWedge c (G.ray l) (G.ray h))) := by
  let W := planarWedge c (G.ray l) (G.ray h)
  let C := A.filter (·∈W)
  have skip {e} (ea : e∈A.erase c) (cv : ConvexPosition (A.erase e))
      (away : ∀j : Fin (A.erase c).card,G.ray j=e → ¬(l≤j ∧ j≤h)) : ConvexPosition C := by
    have sub : C⊆A.erase e := by
      intro p m
      obtain ⟨pa,w⟩ := mem_filter.mp m
      by_cases eq : p=e
      · subst p
        let j := G.point.symm ⟨e,ea⟩
        have val : G.ray j=e := congrArg Subtype.val (G.point.apply_symm_apply _)
        exact (away j val ((G.ray_window lt proper j).mp (val ▸ w))).elim
      exact mem_erase.mpr ⟨eq,pa⟩
    intro p m
    exact inter_extremePoints_subset_extremePoints_of_subset (convexHull_mono (𝕜:=ℝ) (coe_subset.mpr sub))
      ⟨subset_convexHull ℝ _ m,cv p (sub m)⟩
  rcases proper with lo|hi
  · apply skip F.u_mem F.convex_u
    intro j eq bound
    have := (G.first_ray j).mp eq
    have cmp : l.val≤j.val := bound.1
    omega
  · apply skip F.v_mem F.convex_v
    intro j eq bound
    have := (G.last_ray j).mp eq
    have cmp : j.val≤h.val := bound.2
    omega

/-- A window spanning four full sectors, including those with a backward
bounding ray next to one of the two outer vertices. -/
theorem four_fan (ca : c∈A) (dis : Disjoint A B) (s : ℕ) (fit : s+4<(A.erase c).card)
    (proper : 0<s ∨ s+5<(A.erase c).card) :
    ∃ f : FourSectorFan A B c (planarWedge c (G.ray ⟨s,by omega⟩) (G.ray ⟨s+4,fit⟩)),
      ∀i : Fin 4, f.ray i.castSucc=G.ray ⟨s+i.val,by have := i.isLt; omega⟩ ∧
        f.ray i.succ=G.ray ⟨s+i.val+1,by have := i.isLt; omega⟩ := by
  let J (i : Fin 5) : Fin (A.erase c).card := ⟨s+i.val,by have := i.isLt; omega⟩
  have strict : StrictMono J := fun _ _ h=>Nat.add_lt_add_left h s
  let p : Fin 5 ↪ Space 2 := ⟨fun i=>G.ray (J i),G.injective.comp strict.injective⟩
  have val (i) : p i=G.ray (J i) := rfl
  have prop {l h : Fin 5} : 0<(J l).val ∨ (J h).val+1<(A.erase c).card := by
    change 0<s+l.val ∨ s+h.val+1<(A.erase c).card
    have := h.isLt
    omega
  have whole : (0 : Fin 5)<4 := by decide
  let W := planarWedge c (p 0) (p 4)
  let wi (i : Fin 5) : p i∈W := (G.ray_window (strict whole) prop (J i)).mpr
    ⟨strict.monotone (Fin.zero_le i),strict.monotone (Fin.le_last i)⟩
  let f : FourSectorFan A B c W := ⟨p,fun i=>G.ray_a _,wi,fun i=>G.ray_ne _,
    fun i=>planarWedge_subset_of_endpoints (wi i.castSucc) (wi i.succ),
    (fun i=>G.clean (l:=J i.castSucc) (h:=J i.succ) (by dsimp [J]; omega) prop),
    ?_,?_,?_⟩
  · exact ⟨f,fun _=>⟨rfl,rfl⟩⟩
  · intro b bb bw
    have w := (G.right_iff ca dis (strict whole) prop bb).mp bw
    change s+0<F.rank b ∧ F.rank b≤s+4 at w
    let i : Fin 4 := ⟨F.rank b-s-1,by omega⟩
    refine ⟨i,(G.right_iff ca dis (strict i.castSucc_lt_succ) prop bb).mpr ?_,?_⟩
    · change s+i.val<F.rank b ∧ F.rank b≤s+(i.val+1)
      dsimp [i]; omega
    · intro j hj
      have m := (G.right_iff ca dis (strict j.castSucc_lt_succ) prop bb).mp hj
      change s+j.val<F.rank b ∧ F.rank b≤s+(j.val+1) at m
      exact Fin.ext (show j.val=F.rank b-s-1 by omega)
  · intro l h span
    have lt : l<h := show l.val<h.val by omega
    rw [val,val,G.left_count ca (strict lt) prop]
    change s+h.val-(s+l.val)+2=5
    omega
  · intro l h i lo hi
    have lt := (lo.trans_lt i.castSucc_lt_succ).trans_le hi
    exact G.inside (strict lt) prop (strict.monotone lo) (strict.monotone i.castSucc_lt_succ.le) (strict.monotone hi)

end
end ConvexHoles.CriticalSector.FanLabel
