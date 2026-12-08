import ColorfulKK.FieldPlane

namespace ColorfulKK.FieldPlane
open Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]
abbrev Pt (K : Type*) := K×K

/-- Determinant of the two directed edge vectors. -/
def cross (a b c d : Pt K) := (b.1-a.1)*(d.2-c.2)-(b.2-a.2)*(d.1-c.1)

theorem slope_eq_iff_cross {a b c d : Pt K} (ab : a≠b) (cd : c≠d) :
    slope a b=slope c d ↔ cross a b c d=0 := by
  by_cases h : a.1=b.1 <;> by_cases k : c.1=d.1
  · simp [slope,h,k,cross]
  · have dy : b.2-a.2≠0 := sub_ne_zero.mpr (fun e=>ab (Prod.ext h e.symm))
    have du : d.1-c.1≠0 := sub_ne_zero.mpr (Ne.symm k)
    simp [slope,h,k,cross,dy,du]
  · have dy : d.2-c.2≠0 := sub_ne_zero.mpr (fun e=>cd (Prod.ext k e.symm))
    have du : b.1-a.1≠0 := sub_ne_zero.mpr (Ne.symm h)
    simp [slope,h,k,cross,dy,du]
  · rw [slope,if_neg h,slope,if_neg k,Option.some.injEq,div_eq_div_iff (sub_ne_zero.mpr (Ne.symm h))
       (sub_ne_zero.mpr (Ne.symm k)),cross,sub_eq_zero]
    constructor <;> intro e <;> linear_combination -e

theorem cross_swap (a b c d : Pt K) : cross a b c d= -cross c d a b := by unfold cross; ring
theorem cross_rev_left (a b c d : Pt K) : cross b a c d= -cross a b c d := by unfold cross; ring
theorem cross_rev_right (a b c d : Pt K) : cross a b d c= -cross a b c d := by unfold cross; ring

def frame (a b c x : Pt K) : Pt K :=
  (a.1+(b.1-a.1)*x.1+(c.1-a.1)*x.2,a.2+(b.2-a.2)*x.1+(c.2-a.2)*x.2)

@[simp] theorem frame_zero (a b c : Pt K) : frame a b c (0,0)=a := by ext <;> simp [frame]
@[simp] theorem frame_one_zero (a b c : Pt K) : frame a b c (1,0)=b := by ext <;> simp [frame]
@[simp] theorem frame_zero_one (a b c : Pt K) : frame a b c (0,1)=c := by ext <;> simp [frame]

theorem frame_cross (a b c u v w z : Pt K) :
    cross (frame a b c u) (frame a b c v) (frame a b c w) (frame a b c z)=cross a b a c*cross u v w z := by
  simp only [frame,cross]; ring

def frameEquiv (a b c : Pt K) (ind : cross a b a c≠0) : Pt K≃Pt K where
  toFun := frame a b c
  invFun y := (cross a y a c/cross a b a c,cross a b a y/cross a b a c)
  left_inv x := by
    apply Prod.ext <;> apply (div_eq_iff ind).mpr <;> unfold cross frame <;> ring
  right_inv x := by
    apply Prod.ext <;> simp only [frame]
    all_goals
      generalize hd : cross a b a c=d at ind ⊢
      field_simp [ind]
      rw [←hd]
      unfold cross
      ring

variable (K) [Fintype K]
theorem independent_of_rainbow {a b c : Pt K} (h : (graph K).Rainbow a b c) : cross a b a c≠0 := by
  intro zero
  apply h.2.2.2.2.2.2.1
  rw [color_of_ne K h.1,color_of_ne K h.2.1,(slope_eq_iff_cross h.1 h.2.1).mpr zero]

end
end ColorfulKK.FieldPlane
