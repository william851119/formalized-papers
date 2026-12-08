import CliquePowers.EntropyBounds
import CliquePowers.EntropyBits
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field

namespace KKEntropy.Rainbow
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section

/-- Claim 3.1. The cross entropy is minimized at the Bernoulli law itself.
The support hypotheses make the endpoint logarithms well defined. -/
theorem claim3_1 (c z : ℝ) (hc : 0≤c) (c1 : c≤1) (hz : 0≤z) (z1 : z≤1)
    (left : 0<c → 0<z) (right : c<1 → z<1) :
    -(c*log c+(1-c)*log (1-c)) ≤ -(c*log z+(1-c)*log (1-z)) := by
  let P := bernoulli c hc c1
  let Q := bernoulli z hz z1
  have support (b : Bool) : 0<P.mass b → 0<Q.mass b := by
    cases b
    · change 0<1-c → 0<1-z; intro h; linarith [right (by linarith)]
    · exact left
  have bound := (gibbs P Q support).1
  simpa [P,Q,nats,term,bernoulli,add_comm,neg_add] using bound

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Conditional Gibbs comparison, applied in §3.1 to the two orientations of
an unordered edge. The predictor may vanish away from the observed support. -/
theorem conditional_cross_entropy (P : Law α) (T : α→β) (X : α→γ) (w : β→γ→ℝ)
    (nn : ∀ t x, 0≤w t x) (norm : ∀ t, (∑ x,w t x)≤1)
    (absolute : ∀ a, 0<P.mass a → 0<w (T a) (X a)) :
    given P X T ≤ -(∑ a, P.mass a*log (w (T a) (X a))) := by
  let M := push P T
  let D := push P (fun a => (T a,X a))
  let q (u : β×γ) := M.mass u.1*w u.1 u.2
  have abs (u : β×γ) (h : 0<D.mass u) : 0<q u := by
    obtain ⟨a,rfl,ha⟩ := (push_mass_pos_iff ..).mp h
    exact mul_pos (push_mass_pos_of P T ha) (absolute a ha)
  have cap := log_partition D q (fun u => mul_nonneg (M.nonneg _) (nn ..)) abs
  have total : (∑ u, q u)≤1 := by
    rw [Fintype.sum_prod_type,←M.total]
    apply sum_le_sum
    intro t _
    change (∑ x,M.mass t*w t x)≤M.mass t
    rw [←mul_sum]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (norm t) (M.nonneg t)
  have pos : 0<∑ u,q u := by
    obtain ⟨u,hu⟩ := support_nonempty D
    exact (abs u ((mem_support D u).mp hu)).trans_le
      (single_le_sum (s:=univ) (f:=q) (fun i _ => mul_nonneg (M.nonneg _) (nn ..)) (mem_univ u))
  have nonpos : log (∑ u,q u)≤0 := (log_le_log pos total).trans_eq log_one
  have rewriteSum := push_expect P (fun a => (T a,X a)) (fun u => log (q u))
  change (∑ u,D.mass u*log (q u))=_ at rewriteSum
  have one (a : α) : P.mass a*log (q (T a,X a)) =
      P.mass a*log (M.mass (T a))+P.mass a*log (w (T a) (X a)) := by
    rcases (P.nonneg a).eq_or_lt with z|hp
    · simp [←z]
    · dsimp only [q]
      rw [log_mul (push_mass_pos_of P T hp).ne' (absolute a hp).ne',mul_add]
  rw [rewriteSum] at cap
  simp_rw [one] at cap
  rw [sum_add_distrib] at cap
  have subset := nats_push P T
  change nats M = -_ at subset
  change nats D-nats M≤_
  linarith

omit [Fintype α] in
/-- Jensen's logarithm inequality for a uniform draw from a finite list of
positive numbers. -/
theorem log_average {S : Finset α} (nonempty : S.Nonempty) (f : α→ℝ)
    (pos : ∀ x∈S, 0<f x) :
    (∑ x∈S,log (f x))/(S.card:ℝ)≤log ((∑ x∈S,f x)/(S.card:ℝ)) := by
  have sc : (0:ℝ)<S.card := Nat.cast_pos.mpr (card_pos.mpr nonempty)
  let a := (∑ x∈S,f x)/(S.card:ℝ)
  have ap : 0<a := div_pos (sum_pos pos nonempty) sc
  have point (x : α) (hx : x∈S) : log (f x)-log a≤f x/a-1 := by
    simpa only [log_div (pos x hx).ne' ap.ne'] using log_le_sub_one_of_pos (div_pos (pos x hx) ap)
  have bound := sum_le_sum point
  rw [sum_sub_distrib,sum_sub_distrib,←sum_div] at bound
  have id : (∑ x∈S,f x)/a=S.card := by
    apply (div_eq_iff ap.ne').mpr
    dsimp [a]; field_simp
  rw [id] at bound
  simp only [sum_const,nsmul_eq_mul,mul_one,sub_self] at bound
  apply (div_le_iff₀ sc).mpr
  change _≤log a*S.card
  linarith

end
end KKEntropy.Rainbow
