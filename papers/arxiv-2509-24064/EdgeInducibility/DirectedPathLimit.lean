import EdgeInducibility.DirectedBlowup
import EdgeInducibility.DirectedTournament

namespace EdgeInducibility.DAG
open Filter

/-- Theorem A.1. The largest asymptotic proportion of induced ordinary
directed three-vertex paths in an acyclic directed host is one quarter. -/
theorem theoremA_1 : DAG.inducibility=1/4 := by
  apply le_antisymm _ density_lower
  have finite : ∀ᶠ n : ℕ in atTop,(extremum n:ℝ)/(n:ℝ)^3≤1/24 := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    obtain ⟨D,eq⟩ := attained n
    have up := D.finite_path_upper
    rw [Fintype.card_fin,eq] at up
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have le := limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop
    (Eventually.of_forall (fun n : ℕ=>show 0≤(extremum n:ℝ)/(n:ℝ)^3 by positivity))) finite
  rw [limsup_choose_normalization 3 extremum extremum_le] at le
  change limsup (fun n:ℕ=>(extremum n:ℝ)/(n.choose 3:ℝ)) atTop≤_
  norm_num [Nat.factorial] at le
  linarith

end EdgeInducibility.DAG
