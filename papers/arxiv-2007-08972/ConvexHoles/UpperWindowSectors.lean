import ConvexHoles.UpperWindowCounts

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- A three-point left window has no intervening left ray. -/
theorem primitive_of_card_three {A : Finset (Space 2)} {c a b : Space 2}
    (ca : c∈A) (aa : a∈A) (ba : b∈A) (ac : c≠a) (bc : c≠b) (ab : a≠b)
    (size : (A.filter (·∈planarWedge c a b)).card=3) :
    ∀x∈A,x∈planarWedge c a b → x=c ∨ x=a ∨ x=b := by
  obtain ⟨w₀,w₁,w₂⟩ := wedge_vertices c a b
  have eq : ({c,a,b}:Finset _) = A.filter (·∈planarWedge c a b) :=
    eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨ca,w₀⟩) (insert_subset
      (mem_filter.mpr ⟨aa,w₁⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ba,w₂⟩)))) (by simp [size,ac,bc,ab])
  intro x xa xw
  have z : x∈({c,a,b}:Finset _) := eq ▸ mem_filter.mpr ⟨xa,xw⟩
  simpa using z

theorem upperWindow_apex {c u v : Space 2} (K : ReflexCoordinates c u v) : c∈upperWindow c u v := by
  unfold upperWindow
  split_ifs
  · exact (wedge_vertices ..).1
  · exact (K.wide c).mpr (.inl K.αc.le)

/-- Nestedness of the first convex sector in a longer upper window,
including the case when that longer window sweeps more than half a turn. -/
theorem upperWindow_terminal_subset {c u v top : Space 2} (ul : u 0<c 0) (vr : c 0<v 0)
    (tr : c 0<top 0) (ut : raySlope c u<raySlope c top) (vt : raySlope c v≤raySlope c top)
    (ne : raySlope c u≠raySlope c v) : planarWedge c top u ⊆ upperWindow c u v := by
  by_cases uv : raySlope c u<raySlope c v
  · have t := (upperWindow_forward ul vr tr ne).mpr vt
    rw [upperWindow,if_pos uv] at t ⊢
    exact planarWedge_subset_of_endpoints t (wedge_vertices ..).2.2
  · have vu := lt_of_le_of_ne (le_of_not_gt uv) ne.symm
    have ori : 0<planarOrientation c u v :=
      (orientation_eq_slope_difference ul.ne.symm vr.ne).symm ▸ mul_pos_of_neg_of_neg
        (mul_neg_of_neg_of_pos (sub_neg.mpr ul) (sub_pos.mpr vr)) (sub_neg.mpr vu)
    have ot : 0<planarOrientation c top u :=
      (orientation_eq_slope_difference tr.ne ul.ne.symm).symm ▸ mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (sub_pos.mpr tr) (sub_neg.mpr ul)) (sub_neg.mpr ut)
    intro x xj
    rw [upperWindow,if_neg uv,mem_reflex_iff_sides ori]
    have side := ((mem_wedge_iff_sides ot).mp xj).2
    exact Or.inl (by rw [orientation_swap c x u]; exact neg_nonpos.mpr side)

namespace ForwardOrder

theorem upper_window_sector {A B : Finset (Space 2)} {c : Space 2} (F : ForwardOrder A c)
    (gp : GeneralPosition (A∪B)) (ca : c∈A) (apart : ∀a∈A,∀b∈B,a 0<b 0)
    (clear : ∀a∈A,a≠c → a 0≠c 0) {u : Space 2} (ua : u∈A) (ul : u 0<c 0)
    (back : ∀a∈A,a 0<c 0 → raySlope c u≤raySlope c a) (h : Fin (forwardRays A c).card)
    (ut : raySlope c u<raySlope c (F.ray ⟨0,Nat.zero_lt_of_lt h.isLt⟩))
    {i : ℕ} (ih : i≤h.val) :
    ∃a∈A,∃b∈A,c≠a ∧ c≠b ∧ a≠b ∧
      (∀x∈A,x∈planarWedge c a b → x=c ∨ x=a ∨ x=b) ∧
      planarWedge c a b⊆upperWindow c u (F.ray h) ∧
      wedgeOccupants A B c i=B.filter (·∈planarWedge c a b) := by
  have gpA := generalPosition_subset gp (Finset.subset_union_left (s₁:=A) (s₂:=B))
  have vc (j) : c≠F.ray j := fun e=>(F.right j).ne (congrArg (fun x : Space 2=>x 0) e)
  have uc : c≠u := fun e=>ul.ne (congrArg (fun x : Space 2=>x 0) e.symm)
  have d (j) : u≠F.ray j := fun e=>(ul.trans (F.right j)).ne (congrArg (fun x : Space 2=>x 0) e)
  have diff := raySlope_ne gpA ca ua (F.mem_left h) ul.ne.symm (F.right h).ne (d h)
  let z : Fin (forwardRays A c).card := ⟨0,Nat.zero_lt_of_lt h.isLt⟩
  by_cases atZero : i=0
  · subst i
    have three := F.upper_left_card gpA ca clear ua ul back z
    have eq := F.upper_right_window gpA ca (apart c ca) ua ul z
    have ux : upperWindow c u (F.ray z)=planarWedge c (F.ray z) u := if_pos ut
    rw [ux] at three eq
    exact ⟨_,F.mem_left z,_,ua,vc z,uc,(d z).symm,
      primitive_of_card_three ca (F.mem_left z) ua (vc z) uc (d z).symm three,
      upperWindow_terminal_subset ul (F.right h) (F.right z) ut
        (F.descending.antitone (show z≤h from Nat.zero_le _)) diff,by simpa [wedgeOccupants,z] using eq.symm⟩
  let j : Fin (forwardRays A c).card := ⟨i,ih.trans_lt h.isLt⟩
  let k : Fin (forwardRays A c).card := ⟨i-1,by omega⟩
  have kj : k<j := show i-1 < i from by omega
  have slope := F.descending kj
  have ne : F.ray j≠F.ray k := fun eq=>slope.ne (congrArg (raySlope c) eq)
  have size := F.left_window_card ca kj
  have three : (A.filter (·∈planarWedge c (F.ray j) (F.ray k))).card=3 := by
    rw [size]
    change i-(i-1)+2=3
    omega
  obtain ⟨K⟩ := reflex_coordinates gpA ca ua (F.mem_left h) uc (vc h) (d h)
  refine ⟨_,F.mem_left j,_,F.mem_left k,vc j,vc k,ne,
    primitive_of_card_three ca (F.mem_left j) (F.mem_left k) (vc j) (vc k) ne three,?_,?_⟩
  · intro x xj
    rcases critical_wedge_forward (LinearEquiv.refl ℝ (Space 2)) (F.right j) (F.right k) xj with xc|xr
    · rw [xc]
      exact upperWindow_apex K
    change c 0<x 0 at xr
    have side := ((wedge_as_slope_interval (F.right j) (F.right k) xr slope).mp xj).1
    exact (upperWindow_forward ul (F.right h) xr diff).mpr ((F.descending.antitone (show j≤h from ih)).trans side)
  · ext x
    simp only [wedgeOccupants,mem_filter]
    apply and_congr_right
    intro xb
    rw [F.right_window_iff gp ca apart kj xb]
    change wedgeIndex A c x = i ↔ i - 1 < wedgeIndex A c x ∧ wedgeIndex A c x ≤ i
    omega

end ForwardOrder
end
end ConvexHoles
