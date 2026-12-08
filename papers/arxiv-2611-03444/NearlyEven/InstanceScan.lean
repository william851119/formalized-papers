import NearlyEven.ScanEstimate
import NearlyEven.ScanLocality

namespace NearlyEven.Scan
open Finset EvenDegeneracy.Random CliquePowers.Entropy Filter
open scoped Classical
noncomputable section

/-- Lemma 2.5 for a scan after deleting the prescribed vertices X ∖ U. -/
theorem instance_scan {p : ℝ} (hp : 0<p) (hp' : p<1) :
    ∀ᶠ s : ℕ in atTop, ∀{V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
      (J : Instance V p n) [LinearOrder V] (W A U : Finset V),
      A.card=s → A⊆J.B → U⊆J.X → Disjoint (J.X\U) (W∪A) → (∀x∈W,∀y∈A,x<y) →
      prob J.law (fun ω=>remaining (W∪A) (labelAfter (J.graph ω) (J.labels ω U))
        ∉family A ⌈Real.sqrt (s:ℝ)⌉₊) ≤ ((W∪A).card:ℝ)^2*(1-min p (1-p))^((s:ℝ)/2) := by
  let q := min p (1-p)
  have qp : 0<q := lt_min hp (by linarith)
  have qo : q<1 := (min_le_left ..).trans_lt hp'
  filter_upwards [lemma2_5 qp qo] with s scan
  intro V inst d n J ord W A U size ab ux off before
  obtain rfl : d=ord.toDecidableEq := Subsingleton.elim ..
  let S := W∪A
  let P (R : Finset V) := R∉family A ⌈Real.sqrt (s:ℝ)⌉₊
  have sub : A⊆S := subset_union_right
  have obs (ω) : remaining S (labelAfter (J.graph ω) (J.labels ω U)) =
      remaining S (tapeLabels (observe J U ω)) := by
    rw [tapeLabels_eq]
    exact (observed_remaining J U S ω).symm
  change prob J.law (fun ω=>P (remaining S (labelAfter (J.graph ω) (J.labels ω U))))≤_
  simp_rw [obs]
  apply transfer_event J sub (J.disjoint.symm.mono_left ab) ux off
    (fun η=>P (remaining S (tapeLabels η)))
  intro θ lo hi fresh
  apply localize_rates S A sub P θ lo hi hp.le hp'.le
    ⟨min_le_left ..,by linarith [min_le_right p (1-p)]⟩ fresh
  intro ψ lψ hψ rates
  exact scan W A ψ lψ hψ rates size before

end
end NearlyEven.Scan
