import HypergraphJoints.Conditional
import HypergraphJoints.Weights

namespace HypergraphJoints.Pattern
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {d r : ℕ} (H : Pattern d r) {w : H.Edge → ℝ} (hw : H.Covers w)
    {Ω P : Type*} [Fintype Ω] [Fintype P] {L : Fin r → Type*} [∀ i, Fintype (L i)]

def sample (μ : Law Ω) (i : Fin r) : Law (Ω × H.Class i) := independent μ (H.edgeLaw hw i)

def observation (tuple : Ω → (e : H.Edge) → L e.1) (i : Fin r) (z : Ω × H.Class i) : L i :=
  tuple z.1 ⟨i,z.2⟩

theorem sample_point (μ : Law Ω) (pt : Ω → P) (i : Fin r) :
    push (H.sample hw μ i) (fun z => pt z.1) = push μ pt := by
  rw [show (fun z : Ω × H.Class i => pt z.1) = pt ∘ Prod.fst from rfl,
    ←push_comp, sample, independent_first]

theorem weighted_sample_sum (μ : Law Ω) (g : Ω → H.Edge → ℝ) :
    ∑ i, H.subtotal w i * (∑ z, (H.sample hw μ i).mass z * g z.1 ⟨i,z.2⟩) =
      ∑ a, μ.mass a * ∑ e, w e * g a e := by
  simp only [Fintype.sum_prod_type, Finset.mul_sum, sample, independent]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro e _
  calc
    _ = μ.mass a * (H.subtotal w i * (H.edgeLaw hw i).mass e) * g a ⟨i,e⟩ := by ring
    _ = _ := by rw [H.subtotal_mass hw]; ring

theorem conditional_swap (μ : Law Ω) (pt : Ω → P) {β : Type*} [Fintype β] (f : Ω → β) :
    given μ pt f = nats (push μ pt) + given μ f pt - nats (push μ f) := by
  have swap : nats (push μ (fun a => (f a,pt a))) =
      nats (push μ (fun a => (pt a,f a))) := by
    rw [← nats_push_inj (push μ (fun a => (f a,pt a))) Prod.swap Prod.swap_injective, push_comp]
    rfl
  unfold given
  linarith

end
end HypergraphJoints.Pattern
