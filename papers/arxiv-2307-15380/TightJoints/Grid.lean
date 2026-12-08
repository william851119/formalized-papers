import KKEntropy.Joints.Normalized
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Sum

namespace TightJoints.Grid
open Finset KKEntropy.Joints
noncomputable section

abbrev Point := Fin 4 × Fin 2
abbrev Line := Fin 2 ⊕ Fin 4

/-- The four-column, two-row real affine grid. The horizontal line is selected first. -/
def grid : Configuration ℝ Point Line 2 where
  point p := ![(p.1.val:ℝ),(p.2.val:ℝ)]
  distinct := by
    intro p q eq
    apply Prod.ext
    · apply Fin.ext
      have h : (p.1.val:ℝ)=q.1.val := congrFun eq 0
      exact_mod_cast h
    · apply Fin.ext
      have h : (p.2.val:ℝ)=q.2.val := congrFun eq 1
      exact_mod_cast h
  base l := l.elim (fun y => ![0,(y.val:ℝ)]) (fun x => ![(x.val:ℝ),0])
  direction l := l.elim (fun _ => ![1,0]) (fun _ => ![0,1])
  pick p i := if i=0 then Sum.inl p.2 else Sum.inr p.1
  incident := by
    intro p i
    fin_cases i
    · refine ⟨p.1.val,?_⟩
      ext j; fin_cases j <;> simp
    · refine ⟨p.2.val,?_⟩
      ext j; fin_cases j <;> simp
  independent := by
    intro p
    let f (i : Fin 2) : Fin 2→ℝ := (if i=0 then Sum.inl p.2 else Sum.inr p.1 : Line).elim
      (fun _ => ![1,0]) (fun _ => ![0,1])
    change LinearIndependent ℝ f
    have h : f=
        ⇑(Pi.basisFun ℝ (Fin 2)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [f,Pi.basisFun_apply]
    rw [h]
    exact (Pi.basisFun ℝ (Fin 2)).linearIndependent

def weight (p : Point) : ℝ := if p.2=0 then ![4,1,1,10] p.1 else 4

def origin : Point := (0,0)

theorem weight_pos (p : Point) : 0<weight p := by
  obtain ⟨x,y⟩ := p
  fin_cases x <;> fin_cases y <;> norm_num [weight]

theorem horizontal : grid.linePoints (grid.pick origin 0)=
    ({(0,0),(1,0),(2,0),(3,0)} : Finset Point) := by
  ext ⟨x,y⟩
  rw [Configuration.mem_linePoints,Configuration.mem_star]
  fin_cases x <;> fin_cases y <;> decide +kernel

theorem vertical : grid.linePoints (grid.pick origin 1)=({(0,0),(0,1)} : Finset Point) := by
  ext ⟨x,y⟩
  rw [Configuration.mem_linePoints,Configuration.mem_star]
  fin_cases x <;> fin_cases y <;> decide +kernel

theorem computed_beta : grid.beta weight origin = ![1/4,1/2] := by
  funext i
  fin_cases i
  · change grid.beta weight origin 0=1/4
    rw [Configuration.beta,Configuration.lineWeight,horizontal]
    rw [show ({(0,0),(1,0),(2,0),(3,0)} : Finset Point).card=4 by decide]
    rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    norm_num [weight,origin]
    change 1-(12:ℝ)/(4+(1+(1+10)))=1/4
    norm_num
  · change grid.beta weight origin 1=1/2
    rw [Configuration.beta,Configuration.lineWeight,vertical]
    norm_num [weight,origin,Finset.sum_insert]

end
end TightJoints.Grid
