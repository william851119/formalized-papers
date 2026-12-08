import HypergraphJoints.Conditional

namespace HypergraphJoints
open CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]

/-- Expected negative log in bits. A positive-mass outcome with zero predictor
contributes positive infinity. A zero-mass outcome contributes zero. -/
def expectedNegLog (P : Law Ω) (x : Ω→ℝ) : WithTop ℝ :=
  if ∀ a,0<P.mass a → 0<x a then ↑(-∑ a, P.mass a*(log (x a)/log 2)) else ⊤

theorem lemma2_4_extended (P : Law Ω) (s : Ω→α) (t : Ω→β) (x : α→β→ℝ)
    {A : ℝ} (ha : 0<A) (nn : ∀ i j,0≤x i j) (rows : ∀ i,∑ j,x i j≤A) :
    ↑(given P t s/log 2-log A/log 2) ≤ expectedNegLog P (fun a => x (s a) (t a)) := by
  unfold expectedNegLog
  split
  · exact WithTop.coe_le_coe.mpr (lemma2_4 P s t x ha nn rows ‹_›)
  · exact le_top

end
end HypergraphJoints
