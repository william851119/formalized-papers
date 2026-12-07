import EmptyBoxes.LimitBounds
import EmptyBoxes.LowerTheorems

namespace EmptyBoxes
open Real
noncomputable section

/-- Theorem 3. -/
theorem theorem3 {d : ℕ} (hd : 0<d) {T R : ℝ}
    (tp : 0<T) (tr : T<R) (h : R-T<log (R/T)) :
    R*exp (-(R-T)/(2*d))≤asymptoticDispersion d :=
  capped_limit hd (dispersion_limit hd) tp tr h

/-- The explicit dimension-dependent consequence in Theorem 3. -/
theorem theorem3_general {d : ℕ} (hd : 0<d) :
    (2*d)/exp 1*(1+exp (-(2*(d:ℝ))))≤asymptoticDispersion d := by
  obtain ⟨tp,tr,h,estimate⟩ := improved_parameters hd
  exact estimate.trans (theorem3 hd tp tr h)

/-- The numerical planar bound in Theorem 3. -/
theorem theorem3_plane : (1.50476:ℝ)≤asymptoticDispersion 2 := by
  apply planar_parameters.2.trans
  have h := theorem3 (d:=2) (by decide) (by norm_num) (by norm_num) planar_parameters.1
  rw [show 2*((2:ℕ):ℝ)=4 by norm_num] at h
  exact h

end
end EmptyBoxes
