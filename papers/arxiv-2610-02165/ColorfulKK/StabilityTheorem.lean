import ColorfulKK.ApproximateModel
import ColorfulKK.StabilityThreshold

namespace ColorfulKK
open CliquePowers CliquePowers.Entropy Real Triangle Stability
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)

theorem near_extremal_plane (P : Law (G.Sample 3)) (sym : G.Symmetric P) (s : Scale r (slack G P)) :
    AffineApproximation G P (slack G P) := by
  obtain ⟨a,_,H,model⟩ := approximate_model G P sym s
  have nonneg : 0≤(r:ℝ)^2*sqrt (slack G P) := by positivity
  apply affineApproximation_of_models G P H (splitLaws G P a) sym s model.num
    (fun {_ _} ne => model.complete _ _ ne) (fun {_ _} ne => model.disjoint _ _ ne) _ _ model.colored
    model.single model.tail model.sameColor
  · linarith
  · simpa only [Nat.cast_mul] using model.perPair

/-- Theorem 6.19. The error in the entropy equation is measured in bits. -/
theorem theorem6_19 (hr : 3≤r) (P : Law (G.Sample 3)) (sym : G.Symmetric P) {ε : ℝ}
    (deficit : 2*bits P=3*bits (push P (G.pair 0 1))+logb 2 (((r:ℝ)-2)/r)-ε)
    (small : ε < stabilityThreshold r) : AffineApproximation G P ε := by
  apply affineApproximation_of_bit_gap G P hr sym (near_extremal_plane G P sym) _ small
  unfold bitDeficit; linarith

/-- Theorem 1.5, with the four conclusions made precise in Theorem 6.19. -/
theorem theorem1_5 (hr : 3≤r) (P : Law (G.Sample 3)) (sym : G.Symmetric P)
    (near : 3*bits (push P (G.pair 0 1))+logb 2 (((r:ℝ)-2)/r)-stabilityThreshold r < 2*bits P) :
    AffineApproximation G P (bitDeficit G P) := by
  apply theorem6_19 G hr P sym <;> unfold bitDeficit <;> linarith

/-- Corollary 1.6. The saving equals an absolute positive constant times r^(-16). -/
theorem corollary1_6 (hr : 3≤r) (absent : ¬∃ (X : Type) (_ : Fintype X), Nonempty (ProjectiveIncidence X (r-1))) :
    ((G.cliques 3).card:ℝ) ≤ (sqrt (2*((r:ℝ)-2)/(9*r)) - 1/(16*10^24*(r:ℝ)^16))*
      ((G.cliques 2).card:ℝ)^(3/2:ℝ) := by
  have h := projective_gap_of_uniform_stability G hr
    (fun ne => near_extremal_plane G (Ordered.law ne) (G.uniform_symmetric ne)) absent
  have id : stabilityThreshold r / 16 = 1/(16*10^24*(r:ℝ)^16) := by
    unfold stabilityThreshold; rw [div_div]; congr 1; ring
  rwa [id] at h

end
end ColorfulKK
