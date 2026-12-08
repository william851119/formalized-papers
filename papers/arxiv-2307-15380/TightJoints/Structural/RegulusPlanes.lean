import TightJoints.Structural.RegulusGeometry
import TightJoints.Structural.PlaneRecognition

namespace TightJoints.Structural.Regulus
open KKEntropy.Joints Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

def tilted (h u y : ℝ) : Set Space := {x | x 2=h*x 0+u*(x 1-y)}
def leftTilt (P : Joint n) := tilted (height P.1) (level P.2*slope P.1.val.1) (ordinate P.1)
def rightTilt (P : Joint n) := tilted (height P.1) (level P.2*slope P.1.val.2) (ordinate P.1)

theorem tilted_coefficients {h u y h' u' y' : ℝ} (eq : tilted h u y=tilted h' u' y') :
    h=h' ∧ u=u' := by
  have test (a b : ℝ) : h*a+u*(b-y)=h'*a+u'*(b-y') := by
    have h₁ : (![a,b,h*a+u*(b-y)] : Space)∈tilted h u y := rfl
    rw [eq] at h₁
    exact h₁
  constructor
  · linarith only [test 0 0,test 1 0]
  · linarith only [test 0 0,test 0 1]

theorem slice_ne_tilted (k : Fin n) (h u y : ℝ) : slice k≠tilted h u y := by
  intro eq
  have h₁ : (![0,y,0] : Space)∈tilted h u y := by change (0:ℝ)=h*0+u*(y-y); ring
  rw [←eq] at h₁
  have zero : (0:ℝ)=level k := h₁
  exact (level_pos k).ne' zero.symm

private theorem chart_coordinates (P : Joint n) (v : Space) :
    (configuration n).chart P v=
    ![v 0+level P.2,v 1+v 2+ordinate P.1,v 0*height P.1+v 1*(level P.2*slope P.1.val.1)+
      v 2*(level P.2*slope P.1.val.2)+level P.2*height P.1] := by
  rw [chart_expansion]
  ext j
  fin_cases j <;> simp [configuration,point,direction,chosen,Fin.sum_univ_three,Pi.add_apply]

theorem local_planes (P : Joint n) :
    planeAt (configuration n) P 0=slice P.2 ∧ planeAt (configuration n) P 1=rightTilt P ∧
      planeAt (configuration n) P 2=leftTilt P := by
  have diff : level P.2*slope P.1.val.1-level P.2*slope P.1.val.2≠0 :=
    sub_ne_zero.mpr (fun eq => (slope_strict P.1.property).ne (mul_left_cancel₀ (level_pos _).ne' eq))
  have gen (i : Fin 3) (S : Set Space) (h : ∀z : Space,z i=0 ↔ (configuration n).chart P z∈S) :
      planeAt (configuration n) P i=S := by
    ext x
    obtain ⟨z,rfl⟩ := ((configuration n).chart P).surjective x
    simpa only [planeAt,Set.mem_setOf_eq,AffineEquiv.symm_apply_apply] using h z
  refine ⟨gen 0 _ (fun z => ?_),gen 1 _ (fun z => ?_),gen 2 _ (fun z => ?_)⟩
  · rw [chart_coordinates]; change z 0=0 ↔ z 0+level P.2=level P.2; simp
  · rw [chart_coordinates]
    change z 1=0 ↔ z 0*height P.1+z 1*(level P.2*slope P.1.val.1)+z 2*(level P.2*slope P.1.val.2)+level P.2*height P.1=height P.1*(z 0+level P.2)+(level P.2*slope P.1.val.2)*(z 1+z 2+ordinate P.1-ordinate P.1)
    constructor
    · intro eq; simp only [eq]; ring
    · intro eq
      apply (mul_eq_zero.mp (show z 1*(level P.2*slope P.1.val.1-level P.2*slope P.1.val.2)=0 by
        linear_combination eq)).resolve_right diff
  · rw [chart_coordinates]
    change z 2=0 ↔ z 0*height P.1+z 1*(level P.2*slope P.1.val.1)+z 2*(level P.2*slope P.1.val.2)+level P.2*height P.1=height P.1*(z 0+level P.2)+(level P.2*slope P.1.val.1)*(z 1+z 2+ordinate P.1-ordinate P.1)
    constructor
    · intro eq; simp only [eq]; ring
    · intro eq
      exact (mul_eq_zero.mp (show z 2*(level P.2*slope P.1.val.1-level P.2*slope P.1.val.2)=0 by
        linear_combination -eq)).resolve_right diff

private theorem line_planes (P : Joint n) :
    linePlanes (configuration n) P 0={rightTilt P,leftTilt P} ∧
    linePlanes (configuration n) P 1={slice P.2,leftTilt P} ∧
    linePlanes (configuration n) P 2={slice P.2,rightTilt P} := by
  have e0 : (univ : Finset (Fin 3)).erase 0={1,2} := by decide
  have e1 : (univ : Finset (Fin 3)).erase 1={0,2} := by decide
  have e2 : (univ : Finset (Fin 3)).erase 2={0,1} := by decide
  simp [linePlanes,e0,e1,e2,(local_planes P).1,(local_planes P).2.1,(local_planes P).2.2]

/-- On a line shared by two different horizontal slices, no determined
hyperplane is shared. -/
theorem pair_no_planes (p : Pair n) {k l : Fin n} (ne : k≠l) :
    Disjoint (linePlanes (configuration n) (p,k) 0) (linePlanes (configuration n) (p,l) 0) := by
  rw [(line_planes _).1,(line_planes _).1]
  have diff (a b : Fin n) : tilted (height p) (level k*slope a) (ordinate p)≠
      tilted (height p) (level l*slope b) (ordinate p) := fun eq =>
    ne (congrArg Prod.snd (weighted_slope_inj (a₁:=(a,k)) (a₂:=(b,l)) (tilted_coefficients eq).2))
  simp [rightTilt,leftTilt,Finset.disjoint_left,diff]

private theorem slice_one {p q : Pair n} (ne : p≠q) (k : Fin n) (i : Fin n)
    (hi : height p=slope i*ordinate p+offset i) (hj : height q=slope i*ordinate q+offset i) :
    (({slice k,tilted (height p) (level k*slope i) (ordinate p)} : Finset (Set Space))∩
      {slice k,tilted (height q) (level k*slope i) (ordinate q)}).card=1 := by
  have height_diff : height p≠height q := fun h => ne (ordinate_inj (mul_left_cancel₀ (slope_pos _).ne'
    (add_right_cancel (hi.symm.trans (h.trans hj)))))
  have diff : tilted (height p) (level k*slope i) (ordinate p)≠
      tilted (height q) (level k*slope i) (ordinate q) := fun eq => height_diff (tilted_coefficients eq).1
  have eq : ({slice k,tilted (height p) (level k*slope i) (ordinate p)} : Finset (Set Space))∩
      {slice k,tilted (height q) (level k*slope i) (ordinate q)}={slice k} := by
    ext x
    simp only [mem_inter,mem_insert,mem_singleton]
    grind
  rw [eq,card_singleton]

/-- The precise count in Example 4.9. At distinct joints on one of the
slice lines only the slice hyperplane is shared. -/
theorem shared_plane_count {P Q : Joint n} (ne : P≠Q) {a b : Fin 3}
    (same : chosen P a=chosen Q b) :
    (linePlanes (configuration n) P a∩linePlanes (configuration n) Q b).card=
      if a=0 then 0 else 1 := by
  obtain ⟨p,k⟩ := P
  obtain ⟨q,l⟩ := Q
  fin_cases a <;> fin_cases b <;> simp [chosen] at same ⊢
  · subst q
    have kl : k≠l := fun eq => ne (eq ▸ rfl)
    exact disjoint_iff_inter_eq_empty.mp (pair_no_planes p kl)
  all_goals obtain ⟨eq,rfl⟩ := same
  all_goals have pq : p≠q := fun h => ne (h ▸ rfl)
  all_goals first
    | rw [(line_planes _).2.1,(line_planes _).2.1]
    | rw [(line_planes _).2.1,(line_planes _).2.2]
    | rw [(line_planes _).2.2,(line_planes _).2.1]
    | rw [(line_planes _).2.2,(line_planes _).2.2]
  all_goals simp only [leftTilt,rightTilt]
  all_goals rw [eq]
  all_goals apply slice_one pq
  all_goals first | rfl | exact height_right _ | rw [←eq]; rfl | rw [←eq]; exact height_right _

end
end TightJoints.Structural.Regulus
