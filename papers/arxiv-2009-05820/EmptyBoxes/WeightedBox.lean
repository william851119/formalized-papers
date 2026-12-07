import EmptyBoxes.WeightProduct
import EmptyBoxes.Weights
import EmptyBoxes.LowerScale
import EmptyBoxes.Padding

namespace EmptyBoxes
open Real Finset Set MeasureTheory
open scoped Classical
noncomputable section

/-- Translate the cube, shave its faces, and combine the resulting
product with the integral of the chosen logarithmic weight. -/
theorem weighted_empty_box {d n : ℕ} (hd : 0<d) (hn : 0<n) (P : Finset (Point d))
    (card : P.card=n) {δ T R : ℝ} (hδ : 0<δ) (fits : 2*δ<1)
    (volume : (n:ℝ)*(2*δ)^d=R) (t0 : 0≤T) (tr : T<R)
    (cap : T=0 ∨ (R-T)/(1-2*δ)^d<log (R/T)) :
    ∃ b : Box d, b.InUnit ∧ b.EmptyOf P ∧
      (R/n)*exp (-((R-T)/(1-2*δ)^d)/(2*d))≤b.vol := by
  classical
  obtain ⟨integ,integral⟩ := logWeight_integral t0 tr
  obtain ⟨t,avoid,center,total⟩ := averaging d n hd hn P card hδ fits (logWeight R T)
    (logWeight_measurable _ _) (fun r _ => logWeight_nonneg t0 tr.le r)
    (volume.symm ▸ integ) (by intro r hr; rw [volume] at hr; exact if_neg (not_le.mpr hr))
  rw [volume,integral] at total
  have above : ∀ p∈P, T≤radialParameter n (p-t) := by
    rcases cap with z|strict
    · subst T
      exact fun p _ => radialParameter_nonneg n (p-t)
    · exact cap_inactive P t tr.le t0 (total.trans_lt strict)
  obtain ⟨b,inUnit,empty,vol⟩ := lemma4 hd P t hδ center avoid
  rw [weight_product hd hn P t avoid hδ above,volume] at vol
  have scale : (2*δ)^d=R/n := (eq_div_iff (by exact_mod_cast hn.ne')).mpr (by rwa [mul_comm])
  rw [scale] at vol
  refine ⟨b,inUnit,empty,le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (div_nonneg (t0.trans tr.le) (Nat.cast_nonneg n))) vol⟩
  exact div_le_div_of_nonneg_right (neg_le_neg total) (by positivity)

/-- The optimized dispersion inherits every lower bound which holds
for each point configuration, including when points lie on the boundary. -/
theorem le_minDispersion {d n : ℕ} (hd : 0<d) {a : ℝ}
    (bound : ∀ P : Finset (Point d), P.card=n → (∀ x∈P,inCube x) → a≤dispersion P) :
    a≤minDispersion d n := by
  apply le_csInf
  · obtain ⟨Q,_,size,unit⟩ := pad_points hd ∅ (by simp) n
    exact ⟨dispersion Q,Q,by simpa using size,unit,rfl⟩
  · rintro _ ⟨P,sz,u,rfl⟩
    exact bound P sz u

theorem weight_side_bound {d n : ℕ} (hd : 0<d) (hn : 0<n) {T R : ℝ}
    (t0 : 0≤T) (tr : T<R) (fits : side d n R<1)
    (cap : T=0 ∨ (R-T)/(1-side d n R)^d<log (R/T)) :
    (R/n)*exp (-((R-T)/(1-side d n R)^d)/(2*d))≤minDispersion d n := by
  have s : 0<side d n R := side_pos hn (t0.trans_lt tr)
  let δ := side d n R/2
  have ds : 2*δ=side d n R := by dsimp [δ]; ring
  have volume : (n:ℝ)*(2*δ)^d=R := by rw [ds,side_pow hd (t0.trans tr.le)]; field_simp
  apply le_minDispersion hd
  intro P size _
  obtain ⟨b,unit,empty,lower⟩ := weighted_empty_box hd hn P size (δ:=δ) (by dsimp [δ]; positivity)
    (by rwa [ds]) volume t0 tr (by rwa [ds])
  rw [ds] at lower
  exact lower.trans (volume_le_dispersion unit empty)

end
end EmptyBoxes
