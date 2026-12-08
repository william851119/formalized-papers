import EntropyTuran.Extremal.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

namespace EntropyTuran.Extremal
open Finset Function
open scoped Classical
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

def mean (f : X → ℝ) : ℝ := (∑ x,f x) / Fintype.card X

theorem mean_nonneg {f : X → ℝ} (h : ∀x,0≤f x) : 0≤mean f :=
  div_nonneg (sum_nonneg (fun i _ => h i)) (Nat.cast_nonneg _)

theorem mean_mono {f g : X → ℝ} (h : ∀ x,f x≤g x) : mean f≤mean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _=>h i)) (Nat.cast_nonneg _)

theorem mean_equiv (e : X ≃ Y) (f : Y → ℝ) : mean (fun x=>f (e x))=mean f := by
  simp only [mean,e.sum_comp,Fintype.card_congr e]

theorem mean_pair (f : X × Y → ℝ) : mean f = mean (fun x=>mean (fun y=>f (x,y))) := by
  simp only [mean,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,div_eq_mul_inv,←sum_mul,mul_inv_rev,mul_assoc]

theorem mean_swap (f : X → Y → ℝ) : mean (fun x=>mean (f x)) = mean (fun y=>mean (fun x=>f x y)) := by
  simp only [mean,div_eq_mul_inv,←sum_mul]
  rw [sum_comm]
  ring

theorem mean_cons {n : ℕ} (f : (Fin (n+1) → X) → ℝ) :
    mean f=mean (fun x : X=>mean (fun z : Fin n → X=>f (Fin.cons x z))) :=
  (mean_equiv (Fin.consEquiv (fun _ : Fin (n+1)=>X)) f).symm.trans (mean_pair _)

theorem mean_tensor (f : X → ℝ) (t : ℕ) : mean (fun y : Fin t → X=>∏ j,f (y j)) = (mean f)^t := by
  simp only [mean,←Fintype.prod_sum,Fintype.card_fun,Fintype.card_fin,prod_const,card_univ,Nat.cast_pow,div_pow]

theorem mean_pow [Nonempty X] (f : X → ℝ) (nn : ∀x,0≤f x) (q : ℕ) :
    (mean f)^q≤mean (fun x=>(f x)^q) := by
  have c : 0<(Fintype.card X:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have weight : (∑ _ : X, (Fintype.card X:ℝ)⁻¹)=1 := by simp [c.ne']
  have j := (convexOn_pow (𝕜:=ℝ) q).map_sum_le (t:=univ) (w:=fun _ : X=>(Fintype.card X:ℝ)⁻¹)
    (p:=f) (fun _ _=>inv_nonneg.mpr c.le) weight (fun x _=>nn x)
  simpa only [smul_eq_mul,←mul_sum,mean,div_eq_inv_mul] using j

end
end EntropyTuran.Extremal
