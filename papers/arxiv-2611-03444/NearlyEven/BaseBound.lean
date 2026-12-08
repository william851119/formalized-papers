import NearlyEven.CompletionTape

namespace NearlyEven
open Finset EvenDegeneracy.Random Filter
open scoped Classical
noncomputable section

/-- The scans leave the reserved vertices untouched. The matched-star
assignment then gives one successful tape uniformly over every previous U. -/
theorem failure_lt_of_scans {p : ℝ} (hp : 0<p) (hq : p<1) {n : ℕ}
    (scans : ∀ (V : Type) [Fintype V] [DecidableEq V] (J : Instance V p n),
      ∃ A⊆J.B, A.card<(J.B\A).card ∧ ∃ω : Coord V→Bit,
        ∀U∈J.F,∃ R⊆A,∃ final,Run (J.graph ω) (U∪A) (J.labels ω U) R final) :
    failureRate p n<1 := by
  let q := min p (1-p)
  let K := (n^2+n).choose 2+(n^2+n)
  have pos : 0<q := lt_min hp (sub_pos.mpr hq)
  have top : q≤1 := (min_le_left ..).trans hq.le
  have bound : failureRate p n≤1-q^K := by
    apply failureRate_le (sub_nonneg.mpr (pow_le_one₀ pos.le top))
    intro V _ _ J
    obtain ⟨A,hA,room,ω,run⟩ := scans V J
    obtain ⟨_,win⟩ := Completion.good_tape_of_scans J hA room ω run
    exact J.failure_le_of_success win
  exact bound.trans_lt (sub_lt_self _ (pow_pos pos K))

end
end NearlyEven
