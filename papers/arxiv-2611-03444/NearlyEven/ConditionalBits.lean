import NearlyEven.FrozenProduct

namespace NearlyEven
open Finset EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def shiftedRates (θ : I→ℝ) (T : Finset I) (outside : {i : I // i∉T}→Bit) (shift : I→Bit) :=
  frozenRates (fun i=>flipRate (θ i) (shift i)) T outside

def shiftedLaw (θ : I→ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1) (T : Finset I)
    (outside : {i : I // i∉T}→Bit) (shift : I→Bit) :=
  bitPi (shiftedRates θ T outside shift)
    (frozen_nonneg _ (flip_nonneg θ lo hi shift) T outside)
    (frozen_le_one _ (flip_le_one θ lo hi shift) T outside)

theorem shifted_expectation (θ : I→ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1) (T : Finset I)
    (outside : {i : I // i∉T}→Bit) (shift : I→Bit) (f : (I→Bit)→ℝ) :
    (∑u,(bitPi (fun i:↥T=>θ i) (fun i=>lo i) (fun i=>hi i)).mass u *
      f (merge T (fun i=>u i+shift i) outside)) =
    ∑w,(shiftedLaw θ lo hi T outside shift).mass w * f w := by
  unfold shiftedLaw shiftedRates
  rw [freeze_expectation _ (flip_nonneg θ lo hi shift) (flip_le_one θ lo hi shift) T outside]
  exact flip_expectation (fun i:↥T=>θ i) (fun i=>lo i) (fun i=>hi i) (fun i=>shift i)
    (fun w=>f (merge T w outside))

/-- Freeze every coordinate outside T. If an observation copies each fresh
bit up to a known flip, its conditional law is the corresponding product. -/
theorem conditioned_event_bound (θ : I→ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1) (T : Finset I)
    (g : (I→Bit)→I→Bit) (E : (I→Bit)→Prop) {c : ℝ}
    (row : ∀v : {i : I // i∉T}→Bit, ∃ (b : {i : I // i∉T}→Bit) (s : I→Bit),
      (∀u,g (merge T u v)=merge T (fun i=>u i+s i) b) ∧ prob (shiftedLaw θ lo hi T b s) E ≤ c) :
    prob (bitPi θ lo hi) (fun w=>E (g w)) ≤ c := by
  rw [prob_indicator,bitPi_split _ _ _ T]
  let Q := bitPi (fun i:{i : I // i∉T}=>θ i) (fun i=>lo i) (fun i=>hi i)
  calc
    _ ≤ ∑v,Q.mass v*c := by
      apply sum_le_sum
      intro v _
      obtain ⟨b,s,eq,cap⟩ := row v
      apply mul_le_mul_of_nonneg_left _ (Q.nonneg v)
      simp only [eq]
      rw [prob_indicator] at cap
      exact (shifted_expectation θ lo hi T b s (fun w=>if E w then 1 else 0)).le.trans cap
    _ = c := by rw [←sum_mul,Q.total,one_mul]

end
end NearlyEven
