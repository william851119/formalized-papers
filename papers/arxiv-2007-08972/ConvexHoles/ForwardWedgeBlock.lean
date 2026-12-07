import ConvexHoles.SortedWedgeIndices
import ConvexHoles.FourWedgeBound

namespace ConvexHoles.ForwardOrder
open Finset
open scoped Classical
noncomputable section
variable {A B : Finset (Space 2)} {c : Space 2} (F : ForwardOrder A c)

private theorem ray_between {j k i : Fin (forwardRays A c).card} (jk : j < k) (ji : j ≤ i) (ik : i ≤ k) :
    F.ray i∈planarWedge c (F.ray k) (F.ray j) :=
  (wedge_as_slope_interval (F.right k) (F.right j) (F.right i) (F.descending jk)).mpr
    ⟨F.descending.antitone ik,F.descending.antitone ji⟩

theorem window_count (gp : GeneralPosition (A∪B)) (ca : c∈A) (sep : ∀a∈A,∀b∈B,a 0<b 0)
    {l h : Fin (forwardRays A c).card} (lh : l<h) :
    (B.filter (·∈planarWedge c (F.ray h) (F.ray l))).card=
      ∑j∈range (h.val-l.val),(wedgeOccupants A B c (l.val+1+j)).card := by
  let D := B.filter (·∈planarWedge c (F.ray h) (F.ray l))
  let f (b : Space 2) := wedgeIndex A c b-(l.val+1)
  have bounds {b} (hb : b∈D) := (F.right_window_iff gp ca sep lh (mem_filter.mp hb).1).mp (mem_filter.mp hb).2
  change D.card=_
  calc D.card=∑j∈range (h.val-l.val),(D.filter (fun b=>f b=j)).card := by
          apply card_eq_sum_card_fiberwise
          intro b hb
          have := bounds hb
          apply mem_range.mpr
          dsimp [f]
          omega
       _=_ := by
          apply sum_congr rfl
          intro j hj
          congr 1
          ext b
          constructor
          · intro mem
            obtain ⟨bd,eq⟩ := mem_filter.mp mem
            obtain ⟨low,high⟩ := bounds bd
            apply mem_filter.mpr ⟨(mem_filter.mp bd).1,?_⟩
            dsimp [f] at eq
            omega
          · intro mem
            obtain ⟨bb,eq⟩ := mem_filter.mp mem
            have small := mem_range.mp hj
            have bw := (F.right_window_iff gp ca sep lh bb).mpr
              (show l.val<wedgeIndex A c b ∧ wedgeIndex A c b≤h.val by omega)
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨bb,bw⟩,by dsimp [f]; omega⟩

/-- Five consecutive forward rays give a four-sector fan whose geometric
pieces are exactly the four consecutive fibers of the dividing-line index. -/
theorem four_forward_fan (gp : GeneralPosition (A∪B)) (ca : c∈A) (sep : ∀a∈A,∀b∈B,a 0<b 0)
    (s : ℕ) (fit : s+4<(forwardRays A c).card) :
    ∃ fan : FourSectorFan A B c (planarWedge c (F.ray ⟨s+4,fit⟩) (F.ray ⟨s,by omega⟩)),
      ∀i : Fin 4,B.filter (·∈planarWedge c (fan.ray i.castSucc) (fan.ray i.succ))=
        wedgeOccupants A B c (s+1+i.val) := by
  let p (j : Fin 5) : Fin (forwardRays A c).card := ⟨s+j.val,by have := j.isLt; omega⟩
  have strict : StrictMono p := fun i j ij=>show s+i.val<s+j.val from Nat.add_lt_add_left ij s
  let e : Fin 5 ↪ Space 2 :=
    (show Fin 5 ↪ Fin (forwardRays A c).card from ⟨p,strict.injective⟩).trans
      (F.point.toEmbedding.trans (Function.Embedding.subtype _))
  have val (i : Fin 5) : e i=F.ray (p i) := rfl
  let W := planarWedge c (e 4) (e 0)
  let J (i : Fin 4) := planarWedge c (e i.castSucc) (e i.succ)
  have across {z : Space 2} (zb : z∈B) (i : Fin 4) :
      z∈J i ↔ wedgeIndex A c z=s+1+i.val := by
    change z∈planarWedge c (e i.castSucc) (e i.succ) ↔ _
    rw [wedge_swap c (e i.castSucc),val,val,F.right_window_iff gp ca sep (strict i.castSucc_lt_succ) zb]
    change s+i.val<wedgeIndex A c z ∧ wedgeIndex A c z≤s+(i.val+1) ↔ _
    omega
  have outer : (0 : Fin 5)<4 := by decide
  have inW (i : Fin 5) : e i∈W := F.ray_between (strict outer)
    (strict.monotone (Fin.zero_le _)) (strict.monotone (Fin.le_last _))
  have inside (i : Fin 4) : J i ⊆ W := planarWedge_subset_of_endpoints (inW _) (inW _)
  have clean (i : Fin 4) (x) (xa : x∈A) (inJ : x∈J i) :
      x=c ∨ x=e i.castSucc ∨ x=e i.succ := by
    have rev : x∈planarWedge c (F.ray (p i.succ)) (F.ray (p i.castSucc)) :=
      wedge_swap c (e i.castSucc) (e i.succ) ▸ inJ
    have mem := mem_filter.mpr ⟨xa,rev⟩
    rw [F.left_window ca (strict i.castSucc_lt_succ)] at mem
    rcases mem_insert.mp mem with atc|r
    · exact Or.inl atc
    obtain ⟨j,ij,eq⟩ := mem_map.mp r
    obtain ⟨a,b⟩ := mem_Icc.mp ij
    have alt : j=p i.castSucc ∨ j=p i.succ := by
      change s+i.val≤j.val at a
      change j.val≤s+(i.val+1) at b
      rcases (show j.val=s+i.val ∨ j.val=s+(i.val+1) by omega) with hi|hi
      exacts [Or.inl (Fin.ext hi),Or.inr (Fin.ext hi)]
    change F.ray j=x at eq
    exact Or.inr (alt.imp (fun hi=>eq.symm.trans (congrArg F.ray hi)) (fun hi=>eq.symm.trans (congrArg F.ray hi)))
  have split (x) (xb : x∈B) (xw : x∈W) : ∃! i : Fin 4,x∈J i := by
    have limits := (F.right_window_iff gp ca sep (strict outer) xb).mp xw
    change s+0<wedgeIndex A c x ∧ wedgeIndex A c x≤s+4 at limits
    let i : Fin 4 := ⟨wedgeIndex A c x-(s+1),by omega⟩
    refine ⟨i,(across xb i).mpr (by dsimp [i]; omega),?_⟩
    intro j hj
    have := (across xb j).mp hj
    exact Fin.ext (show j.val=wedgeIndex A c x-(s+1) by omega)
  let fan : FourSectorFan A B c W :=
    ⟨e,fun i=>F.mem_left _,inW,fun i eq=>(F.right (p i)).ne (congrArg (fun x : Space 2=>x 0) eq.symm),
      inside,clean,split,?_,?_⟩
  · refine ⟨fan,fun i=>?_⟩
    ext z
    simp only [mem_filter,wedgeOccupants]
    exact and_congr_right (fun zb=>across zb i)
  · intro l h span
    have lt : l<h := by change l.val<h.val; omega
    rw [wedge_swap,val,val,F.left_window_card ca (strict lt)]
    change s+h.val-(s+l.val)+2=5
    omega
  · intro l h i lo hi
    have ord := (lo.trans_lt i.castSucc_lt_succ).trans_le hi
    rw [wedge_swap c (e l) (e h)]
    exact planarWedge_subset_of_endpoints (F.ray_between (strict ord) (strict.monotone lo)
      (strict.monotone (i.castSucc_lt_succ.le.trans hi)))
      (F.ray_between (strict ord) (strict.monotone (lo.trans i.castSucc_lt_succ.le)) (strict.monotone hi))

end
end ConvexHoles.ForwardOrder
