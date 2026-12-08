import EntropyTuran.Extremal.Averages

namespace EntropyTuran.Extremal
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V]

/-- Product of the values on all the transversals of a complete multipartite box. -/
def box {m t : ℕ} (R : (Fin m → V) → ℝ) (g : Fin m → Fin t → V) : ℝ :=
  ∏ a : Fin m → Fin t, R (fun i => g i (a i))

omit [Fintype V] in
private theorem box_cons {m t : ℕ} (R : (Fin (m+1) → V) → ℝ) (y : Fin t → V) (g : Fin m → Fin t → V) :
    box R (Fin.cons y g) = box (fun x=>∏j,R (Fin.cons (y j) x)) g := by
  unfold box
  rw [←(Fin.consEquiv (fun _ : Fin (m+1)=>Fin t)).prod_comp
    (fun a=>R (fun i=>(Fin.cons y g : Fin (m+1) → Fin t → V) i (a i))),
    Fintype.prod_prod_type,prod_comm]
  apply prod_congr rfl
  intro a _
  apply prod_congr rfl
  intro j _
  congr 1
  funext i
  refine Fin.cases ?_ (fun l=>?_) i <;> simp [Fin.consEquiv]

private theorem mean_unique {X : Type*} [Fintype X] [Unique X] (f : X → ℝ) : mean f=f default := by
  simp [mean,Fintype.card_unique]

/-- Repeated averaging gives the complete multipartite supersaturation bound.
Neither the degree of a vertex nor the number of forbidden patterns enters the estimate. -/
theorem box_density [Nonempty V] (m t : ℕ) (R : (Fin m → V) → ℝ) (nn : ∀x,0≤R x) :
    (mean R)^(t^m) ≤ mean (box (t:=t) R) := by
  induction m with
  | zero =>
    simp [mean_unique,box]
    exact (congrArg R (Subsingleton.elim ..)).le
  | succ m ih =>
    let A (x : Fin m→V) := mean (fun v : V=>R (Fin.cons v x))
    let Q (y : Fin t→V) (x : Fin m→V) := ∏j,R (Fin.cons (y j) x)
    have hn (y : Fin t→V) (x : Fin m→V) : 0≤Q y x := prod_nonneg (fun _ _=>nn _)
    have equal : mean R = mean A := (mean_cons R).trans (mean_swap (fun v x=>R (Fin.cons v x)))
    have convertMean : mean (fun x=>(A x)^t) = mean (fun y=>mean (Q y)) := by
      rw [mean_swap Q]
      congr 1
      funext x
      exact (mean_tensor (fun v : V=>R (Fin.cons v x)) t).symm
    have first : (mean R)^t ≤ mean (fun y=>mean (Q y)) := by
      rw [equal,←convertMean]
      exact mean_pow A (fun x=>mean_nonneg (fun v=>nn _)) t
    calc
      _ = ((mean R)^t)^(t^m) := by rw [←pow_mul,pow_succ']
      _ ≤ (mean (fun y=>mean (Q y)))^(t^m) := pow_le_pow_left₀ (pow_nonneg (mean_nonneg nn) _) first _
      _ ≤ mean (fun y=>(mean (Q y))^(t^m)) := mean_pow _ (fun y=>mean_nonneg (hn y)) _
      _ ≤ mean (fun y=>mean (box (t:=t) (Q y))) := mean_mono (fun y=>ih _ (hn y))
      _ = _ := by
        rw [mean_cons (box (t:=t) R)]
        simp only [box_cons,Q]

end
end EntropyTuran.Extremal
