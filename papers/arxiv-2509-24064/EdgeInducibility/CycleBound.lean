import EdgeInducibility.CycleEntropy
import EdgeInducibility.Fractional
import EdgeInducibility.Extrema
import Mathlib.Topology.Algebra.Order.LiminfLimsup

namespace EdgeInducibility
open Finset SimpleGraph Filter Real Cycle
open scoped Classical Topology
noncomputable section

theorem Cycle.fractional : fractionalNumber C₅=5/2 := by
  obtain ⟨x,h,eq⟩ := fractional_attained C₅
  apply le_antisymm
  · have adj : ∀i : Fin 5,C₅.Adj i (1+i) := by decide
    have sums := sum_le_sum (s:=univ) (fun i _ => h.2 _ _ (adj i))
    have rot : (∑ i : Fin 5,x (1+i))=∑ i,x i := Equiv.sum_comp (Equiv.addLeft (1 : Fin 5)) x
    simp only [sum_add_distrib,rot,eq,sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_fin] at sums
    push_cast at sums
    linarith
  · have h : FractionalIndependent C₅ (fun _=>(1/2:ℝ)) :=
      ⟨fun _ => by norm_num,fun _ _ _ => by norm_num⟩
    simpa [sum_const,div_eq_mul_inv] using fractional_sum_le C₅ _ h

/-- Theorem 1.8, with the edge-count normalization of Definition 1.3. -/
theorem theorem1_8 : edgeInducibility C₅ ≤ 1/sqrt 250 := by
  let f (m : ℕ) := (aut C₅:ℝ)*edgeExtremum C₅ m/(2*(m:ℝ))^(5/2:ℝ)
  have cap : ∀ᶠ m : ℕ in atTop,f m≤1/sqrt 250 := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
    obtain ⟨n,H,edges,attain⟩ := edgeExtremum_attained C₅ (by decide) m
    have bound := finite_bound H
    rw [edges,labelled_eq,attain,Nat.cast_mul] at bound
    let M := 2*(m:ℝ)
    have pos : 0<M := by dsimp [M]; positivity
    have posS : (0:ℝ)<sqrt 250 := sqrt_pos.mpr (by norm_num)
    have sq : (M^(5/2:ℝ))^2=M^(5:ℕ) := by
      rw [←rpow_natCast (M^(5/2:ℝ)) 2,←rpow_mul pos.le]; norm_num
    have hs : (sqrt 250)^2=(250:ℝ) := sq_sqrt (by norm_num)
    have prod : (sqrt 250*((aut C₅:ℝ)*edgeExtremum C₅ m))^2 ≤ (M^(5/2:ℝ))^2 := by
      rw [mul_pow,hs,sq]
      simpa [M,mul_comm (aut C₅:ℝ)] using bound
    have mult := (sq_le_sq₀ (by positivity : 0≤sqrt 250*((aut C₅:ℝ)*edgeExtremum C₅ m))
      (rpow_nonneg pos.le _)).mp prod
    apply (div_le_div_iff₀ (rpow_pos_of_pos pos _) posS).mpr
    simpa [mul_comm] using mult
  unfold edgeInducibility
  rw [fractional]
  exact limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop
    (Eventually.of_forall (fun m => show 0≤f m by dsimp [f]; positivity))) cap

end
end EdgeInducibility
