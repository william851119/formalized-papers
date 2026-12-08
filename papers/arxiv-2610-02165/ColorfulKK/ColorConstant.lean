import ColorfulKK.ThreeCounts
import ColorfulKK.PlaneEdgeColors

namespace ColorfulKK.ColorSizes
open Finset Filter Real
open scoped Classical Topology
noncomputable section

def validShares (α : Fin 3→ℝ) : Prop := (∀i,0<α i) ∧ ∑i,α i=1
def normalization (α : Fin 3→ℝ) (m : ℕ) := sqrt (∏i,α i)*(m:ℝ)^(3/2:ℝ)

/-- The uniform asymptotic upper bound in Question 7.1, with a common edge
budget, separate bounds for all three colors, and arbitrary finite vertices. -/
def AdmissibleColorConstant (α : Fin 3→ℝ) (C : ℝ) : Prop :=
  ∀ ε : ℝ,0<ε → ∀ᶠ m : ℕ in atTop,∀ (V : Type) [Fintype V] [DecidableEq V] (G : Graph V 3),
    (∀i,((G.colorEdges i).card:ℝ)≤α i*m) → ((G.cliques 3).card:ℝ)≤(C+ε)*normalization α m

/-- Question 7.1 asks for this value for every positive probability vector. -/
def bestColorConstant (α : Fin 3→ℝ) := sInf {C | AdmissibleColorConstant α C}

theorem sqrt_two_admissible {α : Fin 3→ℝ} (h : validShares α) : AdmissibleColorConstant α (sqrt 2) := by
  intro ε ep
  apply Filter.Eventually.of_forall
  intro m V _ _ G budget
  have a := theorem1_1 G
  rw [Nat.cast_prod] at a
  have b := prod_le_prod (s:=(univ : Finset (Fin 3))) (f:=fun i=>((G.colorEdges i).card:ℝ))
    (g:=fun i=>α i*m) (fun _ _=>Nat.cast_nonneg _) (fun i _=>budget i)
  have norms : normalization α m=sqrt ((∏i,α i)*(m:ℝ)^3) := by
    rw [normalization,sqrt_mul (prod_nonneg (fun i _=>(h.1 i).le)),sqrt_eq_rpow ((m:ℝ)^3),←rpow_natCast_mul (Nat.cast_nonneg m)]
    norm_num
  have eq : (∏i : Fin 3,α i*(m:ℝ))=(∏i,α i)*(m:ℝ)^3 := by rw [prod_mul_distrib]; simp
  rw [eq] at b
  have main := a.trans (sqrt_le_sqrt (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤2)))
  rw [sqrt_mul (by norm_num : (0:ℝ)≤2),←norms] at main
  exact main.trans (mul_le_mul_of_nonneg_right (by linarith) (by rw [norms]; positivity))

end
end ColorfulKK.ColorSizes
