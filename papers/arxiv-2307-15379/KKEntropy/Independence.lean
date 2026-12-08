import CliquePowers.EntropyBits
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace KKEntropy
open CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {Ω I : Type*} [Fintype Ω] [Fintype I] {V : I→Type*} [∀ i, Fintype (V i)]

/-- The law of independent variables with the prescribed one-coordinate marginals. -/
def independentLaw (D : ∀ i, Law (V i)) : Law (∀ i, V i) where
  mass x := ∏ i, (D i).mass (x i)
  nonneg x := prod_nonneg (fun i _ => (D i).nonneg _)
  total := by rw [←Fintype.prod_sum]; simp [Law.total]

/-- Proposition 2.3, including the characterization of equality by mutual
independence of the full collection of random variables. -/
theorem proposition2_3 (P : Law Ω) (X : Ω→∀ i, V i) :
    nats (push P X)≤∑ i, nats (push P (fun a => X a i)) ∧
    (nats (push P X)=∑ i, nats (push P (fun a => X a i)) ↔
      ∀ x, (push P X).mass x=∏ i, (push P (fun a => X a i)).mass (x i)) := by
  let D (i : I) := push P (fun a => X a i)
  let Q := independentLaw D
  have pos (a : Ω) (h : 0<P.mass a) (i : I) : 0<(D i).mass (X a i) :=
    push_mass_pos_of P (fun a => X a i) h
  have g := gibbs (push P X) Q (fun x hx => by
    obtain ⟨a,rfl,ha⟩ := (push_mass_pos_iff P X x).mp hx
    exact prod_pos (fun i _ => pos a ha i))
  have at_point (a : Ω) : P.mass a * log (Q.mass (X a))=∑ i, P.mass a*log ((D i).mass (X a i)) := by
    rcases (P.nonneg a).eq_or_lt with zero|positive
    · simp [←zero]
    · rw [←mul_sum]
      congr 1
      exact log_prod (fun i _ => (pos a positive i).ne')
  have cross : -(∑ x, (push P X).mass x*log (Q.mass x))=∑ i,nats (D i) := by
    rw [push_expect P X (fun x => log (Q.mass x))]
    simp_rw [at_point]
    rw [sum_comm,←sum_neg_distrib]
    exact sum_congr rfl (fun i _ => (nats_push P (fun a => X a i)).symm)
  rw [cross] at g
  exact g

end
end KKEntropy
