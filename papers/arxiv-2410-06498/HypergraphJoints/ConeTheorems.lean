import HypergraphJoints.KeyTheorem
import HypergraphJoints.JointBounds
import HypergraphJoints.ConeZero

namespace HypergraphJoints.Cone
open Finset
open scoped Classical
noncomputable section

private theorem geometric_bound : SimpleBound := by
  intro d r H P L _ _ C w cover hd
  exact Pattern.simpleBound_of_allocation C cover hd (C.theorem3_1 cover hd)

/-- Theorem 1.2. These bounds sandwich both the labeled and unlabeled
copy conventions and include the matching-order construction. -/
theorem theorem1_2 {d : ℕ} {H : Finset (Finset (Fin d))} (noiso : NoIsolates H) :
    ∃c C:ℝ, 0<c ∧ 0<C ∧
      (∀(V : Type) [Fintype V] (G : Finset (Finset V)),
        ((embeddings H G).card:ℝ)≤C*(G.card:ℝ)^(rho H)) ∧
      ∀n≥H.card,∃(V : Type) (inst : Fintype V) (G : Finset (Finset V)),
        G.card=n ∧ c*(n:ℝ)^(rho H)≤(@supports d V inst H 0 G).card :=
  all_copy_estimates geometric_bound noiso

/-- Theorem 1.6. A single upper-bound constant works for all cones
of the given hypergraph. -/
theorem theorem1_6 {d : ℕ} {H : Finset (Finset (Fin d))}
    (noiso : NoIsolates H) (hd : 0<d) :
    ∃C:ℝ,0<C ∧ ∀t n : ℕ,(maximum H t n:ℝ)≤C*(n:ℝ)^(rho H) :=
  upper_of_simpleBound geometric_bound noiso hd

end
end HypergraphJoints.Cone
