import EmptyBoxes.Maximum
import EmptyBoxes.LimitBounds
import EmptyBoxes.UpperTheorem

namespace EmptyBoxes
open Real Filter Topology

/-- The elementary lower bound in the introduction. -/
theorem elementary_dispersion {d : ℕ} (hd : 0<d) (n : ℕ) :
    1/((n:ℝ)+1) ≤ minDispersion d n := by
  have empty : 1≤minDispersion d 0 := by
    apply (le_minDispersion_iff hd).mpr
    intro P sz _
    have eq := Finset.card_eq_zero.mp sz
    subst P
    let b : Box d := ⟨fun _ => 0,fun _ => 1⟩
    exact ⟨b,fun _ => by norm_num [b],by simp [Box.EmptyOf],by simp [Box.vol,b]⟩
  have h := slab_transfer (n:=n) (b:=0) (k:=n+1) hd (by omega) (by simp)
  apply (div_le_iff₀ (by positivity)).mpr
  simpa only [Nat.cast_add,Nat.cast_one,mul_comm (n+1:ℝ)] using empty.trans h

/-- The sharper finite-budget bound before the last simplification in Theorem 2. -/
theorem finite_upper_before_theorem2 {d : ℕ} (hd : 3≤d) (b : ℕ) :
    minDispersion d b ≤ 6000*d*(d+1)*log d/((b:ℝ)+1) := by
  obtain ⟨P,sz,u,cap⟩ := upper_slab_construction hd (fun _ => firstStage_basePrimes hd) b
  exact (minDispersion_le_of_card_le (by omega) sz u).trans cap

/-- The upper bound on the fixed-dimensional asymptotic coefficient at the end of §3. -/
theorem asymptotic_upper_before_theorem2 {d : ℕ} (hd : 3≤d) :
    asymptoticDispersion d ≤ 6000*d*(d+1)*log d := by
  apply le_of_tendsto (dispersion_limit (by omega : 0<d))
  apply Eventually.of_forall
  intro n
  have cap := finite_upper_before_theorem2 hd n
  have h := (le_div_iff₀ (by positivity)).mp cap
  nlinarith [minDispersion_nonneg (d:=d) (n:=n)]

end EmptyBoxes
