import HypergraphJoints.KeyTheorem
import HypergraphJoints.JointBounds
import HypergraphJoints.AxisApplications
import HypergraphJoints.Sharpness

namespace HypergraphJoints
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section

namespace Pattern
variable {d r : ℕ} {K P Ω : Type*} [Field K] [Fintype P] [Fintype Ω]
    {H : Pattern d r} {L : Fin r → Type*} [∀ i, Fintype (L i)] (C : Configuration K H P L)
    {w : H.Edge → ℝ} (hw : H.Covers w) (hd : 0 < d)

include C hw hd in
/-- Theorem 1.12. The simple-joint upper bound holds over every field. -/
theorem theorem1_12 : (Fintype.card P : ℝ) ≤
    H.jointConstant w * ∏ i, (Fintype.card (L i) : ℝ) ^ H.subtotal w i :=
  simpleBound_of_allocation C hw hd (C.theorem3_1 hw hd)

include hd in
/-- Theorem 1.14. Weight each marked point by its optimized entropy multiplicity. -/
theorem theorem1_14 : ∑ p, C.multiplicity hw p ≤
    H.jointConstant w * ∏ i, (Fintype.card (L i) : ℝ) ^ H.subtotal w i :=
  multiplicityBound_of_allocation C hw hd (C.theorem3_1 hw hd)

include hd in
/-- Theorem 1.15. Geometric Shearer in bits for a random joint and witnessing tuple. -/
theorem theorem1_15 (μ : Law Ω) (pt : Ω → P) (T : Ω → H.Tuple L)
    (valid : ∀ a, 0 < μ.mass a → H.Forms L C.flat (C.point (pt a)) (T a)) :
    bits (push μ pt) +
      (∑ i, H.subtotal w i * (given (H.sample hw μ i) (H.observation T i) (fun z => pt z.1) /
        log 2 - bits (H.edgeLaw hw i))) ≤
      (∑ i, H.subtotal w i * bits (push (H.sample hw μ i) (H.observation T i))) +
        log (H.jointConstant w) / log 2 :=
  theorem1_15_of_key C hw hd (C.theorem3_1 hw hd) μ pt T valid
end Pattern

namespace Axis.Axes
variable {d r : ℕ} (S : Axes d r) {V : Fin d → Type*} [∀ i, Fintype (V i)] {w : Fin r → ℝ}

/-- Theorem 1.16. Functional Finner via parallel copies and the tensor-power argument. -/
theorem theorem1_16 (f : (i : Fin r) → S.Fiber (V := V) i → ℝ) (nn : ∀ i y, 0 ≤ f i y)
    (wp : ∀ i, 0 < w i) (cover : ∀ j, 1 ≤ ∑ i, if j ∈ S.coords i then w i else 0) (hd : 0 < d) :
    (∑ x, ∏ i, f i (S.restrict x i) ^ w i) ≤ ∏ i, (∑ y, f i y) ^ w i :=
  S.theorem1_16_of_keys f nn wp cover hd (fun g n =>
    (S.grid (S.tensor g n)).theorem3_1 (S.covers (fun i => (wp i).le) cover) hd)

/-- Theorem 1.17. Weighted Shearer via independent copies of the given random vector. -/
theorem theorem1_17 {Ω : Type*} [Fintype Ω] (μ : Law Ω) (X : Ω → (j : Fin d) → V j)
    (wp : ∀ i, 0 < w i) (cover : ∀ j, 1 ≤ ∑ i, if j ∈ S.coords i then w i else 0) (hd : 0 < d) :
    bits (push μ X) ≤ ∑ i, w i * bits (push μ (fun a (j : S.coords i) => X a j)) := by
  apply S.theorem1_17_of_keys μ X wp cover hd
  have repeated (I : Type) [Fintype I] : S.repeatedKey V w I :=
    (S.grid (V := fun j => I → V j) (fun _ _ => 1)).theorem3_1 (S.covers (fun i => (wp i).le) cover) hd
  exact fun n => repeated (Fin n)
end Axis.Axes

end
end HypergraphJoints
