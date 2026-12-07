import ConvexHoles.SortedWedgeIndices
import ConvexHoles.FixedSectorEnds

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- A counterclockwise primitive sector realizing a particular right
index of the actual divided configuration. -/
structure IndexedPrimitive (A B : Finset (Space 2)) (c : Space 2) (i : ℕ) (u v : Space 2) : Prop where
  first : u∈A
  last : v∈A
  positive : 0<planarOrientation c u v
  clean : ∀a∈A,a∈planarWedge c u v → a=c ∨ a=u ∨ a=v
  right : wedgeOccupants A B c i=B.filter (·∈planarWedge c u v)

namespace ForwardOrder
variable {A B : Finset (Space 2)} {c : Space 2} (F : ForwardOrder A c)

theorem consecutive_primitive (gp : GeneralPosition (A∪B)) (ca : c∈A)
    (sep : ∀a∈A,∀b∈B,a 0<b 0) {l h : Fin (forwardRays A c).card} (next : h.val=l.val+1) :
    IndexedPrimitive A B c h.val (F.ray h) (F.ray l) := by
  have lt : l<h := Fin.lt_def.mpr (by omega)
  refine ⟨F.mem_left _,F.mem_left _,(orientation_pos_iff_slope_lt (F.right _) (F.right _)).mpr (F.descending lt),?_,?_⟩
  · intro x xa xw
    have mem := F.left_window ca lt ▸ (show x∈A.filter (·∈planarWedge c (F.ray h) (F.ray l)) from mem_filter.mpr ⟨xa,xw⟩)
    rcases mem_insert.mp mem with hx|rest
    · exact Or.inl hx
    obtain ⟨j,between,hj⟩ := mem_map.mp rest
    obtain ⟨lo,hi⟩ := mem_Icc.mp between
    have e : j=h ∨ j=l := by
      change l.val≤j.val at lo
      change j.val≤h.val at hi
      rcases (show j.val=h.val ∨ j.val=l.val by omega) with eq|eq
      exacts [Or.inl (Fin.ext eq),Or.inr (Fin.ext eq)]
    change F.ray j=x at hj
    rcases e with rfl|rfl
    exacts [Or.inr (Or.inl hj.symm),Or.inr (Or.inr hj.symm)]
  · ext x
    simp only [wedgeOccupants,mem_filter]
    apply and_congr_right
    intro xb
    rw [F.right_window_iff gp ca sep lt xb]
    omega

/-- Each pair of consecutive indices has the *same* forward ray on its
common boundary. This includes the two terminal, partly backward sectors. -/
theorem adjacent_primitives (gp : GeneralPosition (A∪B)) (ca : c∈A)
    (sep : ∀a∈A,∀b∈B,a 0<b 0) (inner : c∉(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (clear : ∀a∈A,a≠c → a 0≠c 0) (i : Fin (forwardRays A c).card) :
    ∃u v,IndexedPrimitive A B c (i.val+1) u (F.ray i) ∧ IndexedPrimitive A B c i.val (F.ray i) v := by
  let R := forwardRays A c
  have above (a) (ar : a∈R) (first : i.val=0) : raySlope c a≤raySlope c (F.ray i) := by
    let j := F.point.symm ⟨a,ar⟩
    have eq : F.ray j=a := congrArg Subtype.val (F.point.apply_symm_apply _)
    rw [←eq]
    exact F.descending.antitone (show i≤j by change i.val≤j.val; omega)
  have below (a) (ar : a∈R) (last : i.val+1=R.card) : raySlope c (F.ray i)≤raySlope c a := by
    let j := F.point.symm ⟨a,ar⟩
    have eq : F.ray j=a := congrArg Subtype.val (F.point.apply_symm_apply _)
    rw [←eq]
    have ji : j ≤ i := by
      have b : j.val<R.card := j.isLt
      change j.val ≤ i.val
      omega
    exact F.descending.antitone ji
  have left : ∃u,IndexedPrimitive A B c (i.val+1) u (F.ray i) := by
    by_cases top : i.val+1<R.card
    · let j : Fin R.card := ⟨i.val+1,top⟩
      exact ⟨F.ray j,F.consecutive_primitive gp ca sep (l:=i) (h:=j) rfl⟩
    · have last : i.val+1=R.card := by have b : i.val<R.card := i.isLt; omega
      obtain ⟨u,ua,_,ori,clean,eq⟩ := lower_index_sector_at gp ca sep inner clear (F.point i).property
        (fun a ar=>below a ar last)
      exact ⟨u,⟨ua,F.mem_left i,ori,clean,by simpa only [last,R,ray] using eq⟩⟩
  have right : ∃v,IndexedPrimitive A B c i.val (F.ray i) v := by
    by_cases first : i.val=0
    · obtain ⟨v,va,_,ori,clean,eq⟩ := upper_index_sector_at (generalPosition_subset gp Finset.subset_union_left)
        ca (sep c ca) inner clear (F.point i).property (fun a ar=>above a ar first)
      exact ⟨v,⟨F.mem_left i,va,ori,clean,by simpa only [first,ray] using eq⟩⟩
    · let j : Fin R.card := ⟨i.val-1,by have b : i.val<R.card := i.isLt; omega⟩
      exact ⟨F.ray j,F.consecutive_primitive gp ca sep (l:=j) (h:=i) (by change i.val=(i.val-1)+1;omega)⟩
  obtain ⟨u,lu⟩ := left
  obtain ⟨v,rv⟩ := right
  exact ⟨u,v,lu,rv⟩

end ForwardOrder
end
end ConvexHoles
