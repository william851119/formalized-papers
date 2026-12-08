import KKEntropy.TripartiteCount
import CliquePowers.Basic
import Mathlib.Analysis.SpecificLimits.Basic

namespace KKEntropy.Questions.Tripartite
open Finset Filter Real
open scoped Topology
noncomputable section

def ratio (n : ℕ) : ℝ := ((fourSets (pairs n) (triples n)).card:ℝ)^2 /
  ((pairs n).card*((triples n).card:ℝ)^2)

theorem exact_ratio {n : ℕ} (hn : 2≤n) : ratio n=3/2*(1-1/(n:ℝ)) := by
  have choose : (n.choose 2:ℝ)=(n:ℝ)*((n:ℝ)-1)/2 := by
    rw [←CliquePowers.realChoose_natCast,CliquePowers.realChoose,CliquePowers.falling]
    simp [prod_range_succ,Nat.factorial]
  have np : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have cp : (0:ℝ)<n.choose 2 := Nat.cast_pos.mpr (Nat.choose_pos hn)
  rw [ratio,four_count,pair_count,triple_count]
  push_cast
  field_simp
  rw [choose]
  ring

theorem ratio_limit : Tendsto ratio atTop (𝓝 (3/2:ℝ)) := by
  have lim : Tendsto (fun n : ℕ => (3/2:ℝ)*(1-1/(n:ℝ))) atTop (𝓝 ((3/2:ℝ)*(1-0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat)
  apply Tendsto.congr' (f₁:=fun n : ℕ => (3/2:ℝ)*(1-1/(n:ℝ))) ?_ (by simpa using lim)
  filter_upwards [eventually_ge_atTop 2] with n hn using (exact_ratio hn).symm

end
end KKEntropy.Questions.Tripartite
