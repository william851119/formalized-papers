import TightJoints.Structural.RegulusParameters
import Mathlib.LinearAlgebra.Matrix.Notation

namespace TightJoints.Structural.Regulus
open KKEntropy.Joints Finset
open scoped Classical
noncomputable section
variable {n : ℕ}
abbrev Space := Fin 3→ℝ
def surface (i : Fin n) : Set Space := {p | p 2=p 0*(slope i*p 1+offset i)}
def slice (k : Fin n) : Set Space := {p | p 0=level k}
def point (p : Joint n) : Space := ![level p.2,ordinate p.1,level p.2*height p.1]
def base : Line n→Space
  | .inl p => ![0,ordinate p,0]
  | .inr (i,k) => ![level k,0,level k*offset i]
def direction : Line n→Space
  | .inl p => ![1,0,height p]
  | .inr (i,k) => ![0,1,level k*slope i]
def geomLine (l : Line n) : Set Space := Set.range (fun t : ℝ => base l+t • direction l)
def chosen (p : Joint n) : Fin 3→Line n := ![.inl p.1,.inr (p.1.val.1,p.2),.inr (p.1.val.2,p.2)]

theorem pair_line (p : Pair n) (z : Space) :
    z∈geomLine (.inl p) ↔ z 1=ordinate p ∧ z 2=z 0*height p := by
  constructor
  · rintro ⟨t,rfl⟩; simp [base,direction,Pi.add_apply]
  · rintro ⟨hy,hz⟩; refine ⟨z 0,?_⟩; ext i
    fin_cases i <;> simp [base,direction,Pi.add_apply,hy,hz]

theorem slice_line (i k : Fin n) (z : Space) :
    z∈geomLine (.inr (i,k)) ↔ z 0=level k ∧ z 2=level k*(slope i*z 1+offset i) := by
  constructor
  · rintro ⟨t,rfl⟩; simp [base,direction,Pi.add_apply]; ring
  · rintro ⟨hx,hz⟩; refine ⟨z 1,?_⟩; ext a
    fin_cases a <;> simp [base,direction,Pi.add_apply,hx,hz]
    ring

theorem reguli_intersection (p : Pair n) :
    surface p.val.1∩surface p.val.2=geomLine (.inl p)∪{z : Space | z 0=0 ∧ z 2=0} := by
  ext z
  rw [Set.mem_inter_iff,Set.mem_union,pair_line]
  change (z 2=z 0*(slope p.val.1*z 1+offset p.val.1) ∧
    z 2=z 0*(slope p.val.2*z 1+offset p.val.2)) ↔ _ ∨ z 0=0 ∧ z 2=0
  constructor
  · rintro ⟨h₁,h₂⟩
    by_cases zero : z 0=0
    · right; exact ⟨zero,by simpa [zero] using h₁⟩
    · have y := (ordinate_unique p _).mp (mul_left_cancel₀ zero (h₁.symm.trans h₂))
      exact Or.inl ⟨y,by simpa only [y,height] using h₁⟩
  · rintro (⟨y,h⟩|⟨x,h⟩)
    · exact ⟨by simpa only [y,height] using h,by simpa only [y,height_right] using h⟩
    · simp [x,h]

theorem regulus_slice (i k : Fin n) : surface i∩slice k=geomLine (.inr (i,k)) := by
  ext z
  rw [slice_line]
  change (z 2=z 0*(slope i*z 1+offset i) ∧ z 0=level k) ↔ _
  grind

theorem triple_intersection (p : Pair n) (k : Fin n) :
    surface p.val.1∩surface p.val.2∩slice k={point (p,k)} := by
  ext z
  rw [reguli_intersection,Set.mem_inter_iff,Set.mem_union,pair_line,Set.mem_singleton_iff]
  constructor
  · rintro ⟨(⟨y,h⟩|⟨x,_⟩),hx⟩
    · change z 0=level k at hx
      ext i; fin_cases i <;> simp [point,hx,y,h]
    · exact False.elim ((level_pos k).ne' ((show z 0=level k from hx).symm.trans x))
  · rintro rfl; exact ⟨Or.inl ⟨rfl,rfl⟩,rfl⟩

def configuration (n : ℕ) : Configuration ℝ (Joint n) (Line n) 3 where
  point := point
  distinct := fun P Q eq => Prod.ext (ordinate_inj (congrFun eq 1)) (level_inj (congrFun eq 0))
  base := base
  direction := direction
  pick := chosen
  incident := fun P j => by
    have geom : point P∈geomLine (chosen P j) := by
      fin_cases j
      · exact (pair_line ..).mpr ⟨rfl,rfl⟩
      · exact (slice_line ..).mpr ⟨rfl,rfl⟩
      · exact (slice_line ..).mpr ⟨rfl,congrArg (level P.2 * ·) (height_right P.1)⟩
    obtain ⟨t,eq⟩ := geom
    exact ⟨t,eq.symm⟩
  independent := fun P => by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw i
    have x := congrFun hw 0
    have y := congrFun hw 1
    have z := congrFun hw 2
    simp [Fin.sum_univ_three,chosen,direction,Pi.smul_apply] at x y z
    have slope_ne : level P.2*slope P.1.val.1≠level P.2*slope P.1.val.2 :=
      fun eq => (slope_strict P.1.property).ne (mul_left_cancel₀ (level_pos _).ne' eq)
    have yz : w 1*(level P.2*slope P.1.val.1-level P.2*slope P.1.val.2)=0 := by
      linear_combination z-height P.1*x-(level P.2*slope P.1.val.2)*y
    have b := (mul_eq_zero.mp yz).resolve_right (sub_ne_zero.mpr slope_ne)
    fin_cases i <;> simp_all

theorem counts (n : ℕ) :
    Fintype.card (Joint n)=n.choose 2*n ∧ Fintype.card (Line n)=n.choose 2+n^2 := by
  simp [Joint,Line,Fintype.card_prod,Fintype.card_sum,pair_card,pow_two]

end
end TightJoints.Structural.Regulus
