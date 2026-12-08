import HypergraphJoints.Conditional

namespace HypergraphJoints
open CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {P E F : Type*} [Fintype P] [Fintype E] [Fintype F]
    {B : P → Type*} [∀ p, Fintype (B p)]

/-- First select a point, then a tuple according to the law attached to that point. -/
def fiberLaw (ρ : Law P) (ν : (p : P) → Law (B p)) : Law ((p : P) × B p) where
  mass z := ρ.mass z.1 * (ν z.1).mass z.2
  nonneg z := mul_nonneg (ρ.nonneg _) ((ν z.1).nonneg _)
  total := by
    rw [Fintype.sum_sigma]
    simpa only [←mul_sum, (ν _).total, mul_one] using ρ.total

theorem fiberLaw_first (ρ : Law P) (ν : (p : P) → Law (B p)) :
    push (fiberLaw ρ ν) Sigma.fst = ρ := by
  apply Law.ext_mass
  intro p
  rw [push_mass, Fintype.sum_sigma]
  simp only [fiberLaw, ←Finset.ite_sum_zero, ←mul_sum, (ν _).total, mul_one]
  simp

/-- The entropy of an observation conditional on its point is the average of
the entropies of the individual experiments at each point. -/
theorem fiberLaw_given (ρ : Law P) (ν : (p : P) → Law (B p)) (q : Law E)
    (f : (p : P) → B p × E → F) :
    given (independent (fiberLaw ρ ν) q) (fun z => f z.1.1 (z.1.2,z.2)) (fun z => z.1.1) =
      ∑ p, ρ.mass p * nats (push (independent (ν p) q) (f p)) := by
  let law := independent (fiberLaw ρ ν) q
  let localLaw (p : P) := push (independent (ν p) q) (f p)
  let joint := push law (fun z => (z.1.1, f z.1.1 (z.1.2,z.2)))
  have first : push law (fun z => z.1.1) = ρ := by
    rw [show (fun z : ((p : P) × B p) × E => z.1.1) = Sigma.fst ∘ Prod.fst from rfl,
      ←push_comp, independent_first, fiberLaw_first]
  have mass (p : P) (l : F) : joint.mass (p,l) = ρ.mass p * (localLaw p).mass l := by
    change (push _ _).mass _ = ρ.mass p * (push _ _).mass l
    rw [push_mass, push_mass, Fintype.sum_prod_type, Fintype.sum_sigma, Fintype.sum_prod_type]
    simp only [law, independent, fiberLaw, Prod.mk.injEq]
    have row (p' : P) :
        (∑ y : B p', ∑ z : E, if p'=p ∧ f p' (y,z)=l then
          ρ.mass p' * (ν p').mass y * q.mass z else 0) =
        if p'=p then ρ.mass p' * ∑ y : B p', ∑ z : E,
          (if f p' (y,z)=l then (ν p').mass y * q.mass z else 0) else 0 := by
      by_cases eq : p'=p
      · simp [eq, mul_sum, mul_ite, mul_assoc]
      · simp [eq]
    simp_rw [row]
    simp
  change nats joint - nats (push law (fun z => z.1.1)) = _
  rw [first]
  have formula : nats joint = nats ρ + ∑ p, ρ.mass p * nats (localLaw p) := by
    unfold nats
    rw [Fintype.sum_prod_type]
    simp only [mass,term_mul,sum_add_distrib,←sum_mul,←mul_sum,(localLaw _).total,one_mul]
  rw [formula]
  ring

end
end HypergraphJoints
