import CliquePowers.EntropyMap

namespace CliquePowers.Entropy
open Finset Real
noncomputable section
variable {α β : Type*} [Fintype α] [Fintype β]

/-- Sample an independent Bernoulli variable, then use the law on the
corresponding branch. -/
def mix (P Q : Law α) (p q : ℝ) (hp : 0≤p) (hq : 0≤q) (one : p+q=1) : Law α :=
  ⟨fun a => p*P.mass a+q*Q.mass a,
   fun a => add_nonneg (mul_nonneg hp (P.nonneg a)) (mul_nonneg hq (Q.nonneg a)),
   by simpa [sum_add_distrib,←mul_sum,P.total,Q.total] using one⟩

theorem push_mix (P Q : Law α) (p q : ℝ) (hp : 0≤p) (hq : 0≤q) (one : p+q=1)
    (f : α → β) : push (mix P Q p q hp hq one) f =
      mix (push P f) (push Q f) p q hp hq one := by
  classical
  apply Law.ext_mass
  intro b
  simp only [push_mass,mix,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro a _
  split <;> simp

theorem mix_self (P : Law α) (p q : ℝ) (hp : 0≤p) (hq : 0≤q) (one : p+q=1) :
    mix P P p q hp hq one = P := by
  apply Law.ext_mass
  intro a
  simp [mix,←add_mul,one]

theorem nats_mix (P Q : Law α) (p q : ℝ) (hp : 0≤p) (hq : 0≤q) (one : p+q=1)
    (disjoint : ∀ a, P.mass a=0 ∨ Q.mass a=0) :
    nats (mix P Q p q hp hq one) = term p + term q + p*nats P + q*nats Q := by
  have add (a : α) : term (p*P.mass a+q*Q.mass a) = term (p*P.mass a)+term (q*Q.mass a) := by
    rcases disjoint a with h|h <;> simp [h]
  simp only [nats,mix,add,term_mul,sum_add_distrib,←sum_mul,←mul_sum,P.total,Q.total,one_mul]
  ring

/-- Whenever the branch is recoverable from the observation, the mixture
probabilities in Lemma 8 realize this log-sum of effective support sizes. -/
theorem optimized_mixture (P Q : Law α) (disjoint : ∀ a, P.mass a=0 ∨ Q.mass a=0) :
    ∃ (p q : ℝ) (hp : 0≤p) (hq : 0≤q) (one : p+q=1),
      nats (mix P Q p q hp hq one) = log (exp (nats P)+exp (nats Q)) := by
  let Z := exp (nats P)+exp (nats Q)
  have pos : 0<Z := add_pos (exp_pos _) (exp_pos _)
  let p := exp (nats P)/Z
  let q := exp (nats Q)/Z
  have one : p+q=1 := by simp [p,q,←add_div,Z,pos.ne']
  refine ⟨p,q,(div_pos (exp_pos _) pos).le,(div_pos (exp_pos _) pos).le,one,?_⟩
  rw [nats_mix _ _ _ _ _ _ _ disjoint]
  have lp : log p = nats P-log Z := by simp [p,log_div (exp_pos _).ne' pos.ne']
  have lq : log q = nats Q-log Z := by simp [q,log_div (exp_pos _).ne' pos.ne']
  simp only [term,lp,lq]
  change _=log Z
  linear_combination (log Z)*one

end
end CliquePowers.Entropy
