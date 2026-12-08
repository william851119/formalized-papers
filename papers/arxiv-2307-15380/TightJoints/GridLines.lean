import TightJoints.Grid

namespace TightJoints.Grid
open KKEntropy.Joints MvPolynomial Set
noncomputable section

def axis (l : Line) : Fin 2 := l.elim (fun _ => 1) (fun _ => 0)
def fixedValue (l : Line) : ℝ := l.elim (fun y => y.val) (fun x => x.val)
def equation (l : Line) : MvPolynomial (Fin 2) ℝ := X (axis l) + C (-fixedValue l)

theorem equation_degree (l : Line) : (equation l).totalDegree=1 := by
  rw [equation,totalDegree_add_eq_left_of_totalDegree_lt (by simp),totalDegree_X]

/-- The actual real zero locus of each degree-one equation is its affine line. -/
theorem line_parametrization (l : Line) (a : Fin 2→ℝ) :
    eval a (equation l)=0 ↔ ∃ s : ℝ, a=grid.base l+s • grid.direction l := by
  have eq : eval a (equation l)=0 ↔ a (axis l)=fixedValue l := by simp [equation,←sub_eq_add_neg,sub_eq_zero]
  rw [eq]
  cases l with
  | inl y =>
    change a 1=(y.val:ℝ) ↔ _
    constructor
    · intro h
      refine ⟨a 0,?_⟩
      funext i; fin_cases i <;> simp [grid,h]
    · rintro ⟨s,rfl⟩
      simp [grid]
  | inr x =>
    change a 0=(x.val:ℝ) ↔ _
    constructor
    · intro h
      refine ⟨a 1,?_⟩
      funext i; fin_cases i <;> simp [grid,h]
    · rintro ⟨s,rfl⟩
      simp [grid]

theorem actual_incidence (p : Point) (l : Line) :
    eval (grid.point p) (equation l)=0 ↔ p∈grid.linePoints l := by
  obtain ⟨x,y⟩ := p
  rw [Configuration.mem_linePoints,Configuration.mem_star]
  cases l with
  | inl row =>
    simp [equation,axis,fixedValue,grid,Fin.exists_fin_two,←sub_eq_add_neg,sub_eq_zero]
    exact Fin.ext_iff.symm
  | inr col =>
    simp [equation,axis,fixedValue,grid,Fin.exists_fin_two,←sub_eq_add_neg,sub_eq_zero]
    exact Fin.ext_iff.symm

/-- Distinct labels denote distinct geometric lines. -/
theorem lines_injective : Function.Injective (fun l => {a : Fin 2→ℝ | eval a (equation l)=0}) := by
  intro l l' h
  have same (p : Point) : p∈grid.linePoints l ↔ p∈grid.linePoints l' := by
    rw [←actual_incidence,←actual_incidence]
    exact Set.ext_iff.mp h (grid.point p)
  have mark (p) : (∃ i,grid.pick p i=l) ↔ ∃ i,grid.pick p i=l' := by
    simpa only [Configuration.mem_linePoints,Configuration.mem_star] using same p
  cases l with
  | inl y =>
    cases l' with
    | inl z =>
      have t := mark (0,y)
      simp [grid,Fin.exists_fin_two] at t
      exact congrArg Sum.inl t
    | inr x =>
      have t := mark (x+1,y)
      simp [grid,Fin.exists_fin_two] at t
  | inr x =>
    cases l' with
    | inl y =>
      have t := mark (x,y+1)
      simp [grid,Fin.exists_fin_two] at t
    | inr z =>
      have t := mark (x,0)
      simp [grid,Fin.exists_fin_two] at t
      exact congrArg Sum.inr t

end
end TightJoints.Grid
