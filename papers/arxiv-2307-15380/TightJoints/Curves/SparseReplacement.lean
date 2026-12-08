import TightJoints.Curves.TangentLine
import TightJoints.Curves.CostBalance

namespace TightJoints.Curves.Configuration
open Finset
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Fintype L] {d : ℕ} (C : Configuration K P L d)

private def remaining (T : Finset P) (l : L) := C.curvePoints l∩T

private def atSite (T : Finset P) (l : L) (q : C.remaining T l) : Curve d K :=
  C.tangentLine q.val ((C.mem_curvePoints l q.val).mp (mem_inter.mp q.property).1).choose

private def pieces (T : Finset P) (l : L) : Finset (Curve d K) :=
  if (C.curve l).degree≤(C.remaining T l).card then {C.curve l}
  else univ.image (C.atSite T l)

omit [Fintype L] in
private theorem piece_degree (T : Finset P) (l : L) :
    (∑b∈C.pieces T l,b.degree)≤min (C.curve l).degree (C.remaining T l).card := by
  by_cases keep : (C.curve l).degree≤(C.remaining T l).card
  · simp [pieces,keep]
  · rw [pieces,if_neg keep,min_eq_right (le_of_not_ge keep)]
    calc
      _ ≤ ∑q : C.remaining T l,(C.atSite T l q).degree :=
        sum_image_le_of_nonneg (fun _ _=>Nat.zero_le _)
      _ = _ := by simp [atSite,fun p i=>(C.tangentLine_spec p i).1]

omit [Fintype L] in
private theorem piece_witness (T : Finset P) (p : P) (hp : p∈T) (i : Fin d) :
    ∃b∈C.pieces T (C.pick p i),b.Regular (C.point p) ∧ C.direction p i∈b.tangent (C.point p) := by
  let l := C.pick p i
  by_cases keep : (C.curve l).degree≤(C.remaining T l).card
  · exact ⟨C.curve l,by change C.curve l∈C.pieces T l; rw [pieces,if_pos keep]; exact mem_singleton_self _,
      C.regular p i,C.tangent p i⟩
  · have on : p∈C.curvePoints l := (C.mem_curvePoints l _).mpr ⟨i,rfl⟩
    let q : C.remaining T l := ⟨p,mem_inter.mpr ⟨on,hp⟩⟩
    have index : ((C.mem_curvePoints l q.val).mp (mem_inter.mp q.property).1).choose=i :=
      C.pick_injective p ((C.mem_curvePoints l q.val).mp (mem_inter.mp q.property).1).choose_spec
    refine ⟨C.tangentLine p i,?_,(C.tangentLine_spec p i).2⟩
    rw [pieces,if_neg keep]
    exact mem_image.mpr ⟨q,mem_univ _,by simp [atSite,index,q]⟩

/-- For a subset of marked joints, keep each sufficiently populated curve.
Otherwise take one genuine tangent line at each of its surviving marks.
Taking a set of curves can only lower the sum of their degrees. -/
theorem sparse_replacement (T : Finset P) :
    ∃ B : Finset (Curve d K), (∀p∈T,IsJoint (B : Set (Curve d K)) (C.point p)) ∧
      (∑b∈B,b.degree) ≤ ∑l,min (C.curve l).degree ((C.curvePoints l)∩T).card := by
  let assignments := (univ : Finset L).sigma (C.pieces T)
  let B := assignments.image (fun q=>q.2)
  refine ⟨B,?_,?_⟩
  · intro p hp
    choose b member regular direction using C.piece_witness T p hp
    refine ⟨b,C.direction p,fun i=>⟨?_,regular i,direction i⟩,C.independent p⟩
    exact mem_image.mpr ⟨⟨C.pick p i,b i⟩,mem_sigma.mpr ⟨mem_univ _,member i⟩,rfl⟩
  · calc
      _ ≤ ∑q∈assignments,q.2.degree := sum_image_le_of_nonneg (fun _ _=>Nat.zero_le _)
      _ = ∑l,∑b∈C.pieces T l,b.degree := sum_sigma ..
      _ ≤ _ := sum_le_sum (fun l _=>C.piece_degree T l)

end
end TightJoints.Curves.Configuration
