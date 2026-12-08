import NearlyEven.ScanObservation
import NearlyEven.Greedy

namespace NearlyEven.Scan
open Finset EvenDegeneracy.Random CliquePowers.Entropy Real
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {p : ℝ} {n : ℕ} (J : Instance V p n)

theorem shifted_interval (r : ℝ) (b : Bit) (lo : min p (1-p)≤r) (hi : r≤max p (1-p)) :
    min p (1-p) ≤ flipRate r b ∧ flipRate r b ≤ 1-min p (1-p) := by
  have eq : max p (1-p) = 1-min p (1-p) := by rcases le_total p (1-p) with h|h <;> simp [h]
  rw [eq] at hi
  unfold flipRate; split <;> constructor <;> linarith

/-- The conditional scan is governed by independent bits. The interval
bound is needed only for the coordinates queried fresh by Lemma 2.5. -/
theorem transfer_event {A S U : Finset V} (sub : A⊆S) (away : Disjoint A J.X) (ux : U⊆J.X)
    (off : Disjoint (J.X\U) S) (E : (Coord V→Bit)→Prop) {c : ℝ}
    (bound : ∀ (θ : Coord V→ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1),
      (∀i∈freshCoords A S,min p (1-p)≤θ i ∧ θ i≤1-min p (1-p)) → prob (bitPi θ lo hi) E ≤ c) :
    prob J.law (fun ω=>E (observe J U ω)) ≤ c := by
  let T := freshCoords A S
  apply conditioned_event_bound J.rates J.rates_nonneg J.rates_le_one T
  intro v
  let base := merge T (fun _=>0) v
  let b (i : {i : Coord V // i∉T}) := observe J U base i
  let s : Coord V→Bit := Sum.elim (fun _=>0) (priorParity J U base)
  refine ⟨b,s,observed_row J sub away ux off v,?_⟩
  apply bound
  intro i inside
  change min p (1-p) ≤ frozenRates (fun k=>flipRate (J.rates k) (s k)) T b i ∧ _
  simp only [shiftedRates,frozenRates,dif_pos (show i∈T from inside)]
  apply shifted_interval
  · cases i with
    | inl => exact min_le_left ..
    | inr x => exact J.low x
  · cases i with
    | inl => exact le_max_left ..
    | inr x => exact J.high x

section
variable [LinearOrder V]
def rawRemaining (S : Finset V) (η : Coord V→Bit) :=
  remaining S (labelAfter (decode (fun e=>η (.inl e))) (fun w=>η (.inr w)))

theorem observed_remaining (U S : Finset V) (ω : Coord V→Bit) :
    rawRemaining S (observe J U ω) = remaining S (labelAfter (J.graph ω) (J.labels ω U)) := by
  unfold rawRemaining
  change remaining S (labelAfter (decode (encode (J.graph ω))) (J.labels ω U)) = _
  rw [show decode (encode (J.graph ω))=J.graph ω from (edgeCoordinates V).right_inv _]
end

end
end NearlyEven.Scan
