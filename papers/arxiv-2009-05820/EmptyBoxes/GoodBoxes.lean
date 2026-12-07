import EmptyBoxes.Basic

namespace EmptyBoxes
open Finset

/-- Definition 5. The data include the chosen enclosing canonical box. -/
structure GoodPair {d : ℕ} (p : Fin d → ℕ) (n : ℕ) where
  k : Fin d → ℕ
  a : Fin d → ℕ
  b : Fin d → ℕ
  c : Fin d → ℕ
  address : ∀ i, a i < p i ^ k i
  span : ∀ i, b i < c i
  top : ∀ i, c i ≤ p i ^ 3
  lower : 1/(4*(n:ℝ)) ≤ ∏ i, ((c i:ℝ)-(b i:ℝ))/(p i:ℝ)^(k i+3)
  upper : (∏ i, ((c i:ℝ)-(b i:ℝ))/(p i:ℝ)^(k i+3)) ≤ 1/(n:ℝ)

namespace GoodPair
variable {d n : ℕ} {p : Fin d → ℕ}

/-- Membership in the half-open box used in the first construction stage. -/
def Mem (G : GoodPair p n) (x : Point d) : Prop := ∀ i,
  (G.a i:ℝ)/(p i:ℝ)^(G.k i) + (G.b i:ℝ)/(p i:ℝ)^(G.k i+3) ≤ x i ∧
    x i < (G.a i:ℝ)/(p i:ℝ)^(G.k i) + (G.c i:ℝ)/(p i:ℝ)^(G.k i+3)

def step (G : GoodPair p n) := ∏ i, p i^G.k i

def widths (G : GoodPair p n) := ∏ i, (G.c i-G.b i)

theorem widths_pos (G : GoodPair p n) : 0<G.widths :=
  Finset.prod_pos (fun i _ => Nat.sub_pos_of_lt (G.span i))

theorem step_pos (G : GoodPair p n) (hp : ∀ i, 0<p i) : 0<G.step :=
  Finset.prod_pos (fun i _ => pow_pos (hp i) _)

theorem volume_ratio (G : GoodPair p n) :
    (∏ i, ((G.c i:ℝ)-(G.b i:ℝ))/(p i:ℝ)^(G.k i+3)) =
      (G.widths:ℝ)/((G.step:ℝ)*((∏ i,p i):ℝ)^3) := by
  simp only [widths,step,Nat.cast_prod,Nat.cast_pow,Finset.prod_div_distrib,pow_add,
    Finset.prod_mul_distrib,←Finset.prod_pow, Nat.cast_sub (G.span _).le]

end GoodPair
end EmptyBoxes
