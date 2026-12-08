import EvenDegeneracy.AsymptoticsRows
import EvenDegeneracy.Predecessor

namespace EvenDegeneracy.Asymptotics
open Filter Real Finset Recurrence
open scoped Topology
noncomputable section

/-- The two events excluded in a single run are a large completed-prefix deviation
and failure to find a helper before the first such deviation. -/
def runLoss (b p : ℝ) (n : ℕ) : ℝ :=
  ((n:ℝ)+1)*(exp (-(sqrt n))+4*exp (-(p/64*(n:ℝ)^b)))

/-- The two induced graphs each contribute at most four times the rectangle error. -/
def comparisonLoss (b pstar : ℝ) (n : ℕ) : ℝ :=
  8*exp (-(width b n:ℝ)*pstar^2/30)

theorem loss_absorbed {b p pstar : ℝ} (hb : 0<b) (small : b<1/2) (hp : 0<p) (hs : 0<pstar) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ n : ℕ in atTop,
      2*runLoss b p n+comparisonLoss b pstar n≤exp (-(K*(n:ℝ)^b)) := by
  let c := min 1 (min (p/64) (pstar^2/60000))
  have cp : 0<c := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [rectangle_size hb small hs,polynomial_exp hb cp 28 1,
    eventually_ge_atTop (1:ℕ)] with n rect bound hn
  let z := (n:ℝ)^b
  let e := exp (-(c*z))
  have one : 1≤(n:ℝ) := by exact_mod_cast hn
  have zp : 0≤z := rpow_nonneg (Nat.cast_nonneg _) _
  have sq : z≤sqrt n := by rw [sqrt_eq_rpow]; exact rpow_le_rpow_of_exponent_le one small.le
  have c₁ : c≤1 := min_le_left ..
  have c₂ : c≤p/64 := (min_le_right ..).trans (min_le_left ..)
  have c₃ : c≤pstar^2/60000 := (min_le_right ..).trans (min_le_right ..)
  have first : exp (-(sqrt n))≤e := exp_le_exp.mpr (by dsimp only [z] at sq ⊢; linarith [mul_le_mul_of_nonneg_right c₁ zp])
  have second : exp (-(p/64*z))≤e := exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right c₂ zp])
  have third : exp (-(width b n:ℝ)*pstar^2/30)≤e :=
    rect.2.trans (exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right c₃ zp]))
  have run : runLoss b p n≤((n:ℝ)+1)*(5*e) := by
    unfold runLoss
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change _+4*exp (-(p/64*z))≤_
    linarith
  have eps : 0≤e := (exp_pos _).le
  calc
    _ ≤ 2*(((n:ℝ)+1)*(5*e))+8*e := by unfold comparisonLoss; linarith
    _ ≤ 28*(n:ℝ)*e := by nlinarith [mul_le_mul_of_nonneg_right one eps]
    _ ≤ _ := by simpa only [pow_one] using bound

theorem window_nonempty (b : ℝ) (n : ℕ) : (sizeWindow n (window b n)).Nonempty := by
  refine ⟨n/4,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
  have divmod := Nat.div_add_mod n 4
  have modlt := Nat.mod_lt n (by decide : 0<4)
  have eq : (4:ℝ)*(n/4:ℕ)+(n%4:ℕ)=n := by exact_mod_cast divmod
  have lt : ((n%4:ℕ):ℝ)<4 := by exact_mod_cast modlt
  unfold window
  apply abs_le.mpr
  constructor <;> linarith [rpow_nonneg (Nat.cast_nonneg n) (2*b),rpow_nonneg (Nat.cast_nonneg n) (3/4)]

/-- Equation (5.5) with the integer maximum of the squared failure probabilities
and a single shrinking relative window for both remaining graphs. -/
theorem window_recurrence {b p pstar : ℝ} (hb : 0<b) (small : b<1/2)
    (hp : 0<p) (hs : 0<pstar) (f : ℕ → ℝ) (unit : ∀n,0≤f n ∧ f n≤1)
    (finite : ∀ᶠ n : ℕ in atTop,
      (1-2*runLoss b p n-comparisonLoss b pstar n)*
        (1-(sizeWindow n (window b n)).sup' (window_nonempty b n) (fun i=>f i^2))≤1-f n) :
    WindowRecurrence f b := by
  obtain ⟨K,pos,errors⟩ := loss_absorbed hb small hp hs
  refine ⟨K,pos,window b,window_sublinear small,?_⟩
  filter_upwards [errors,finite] with n h e
  refine ⟨window_nonempty b n,le_trans ?_ e⟩
  apply mul_le_mul_of_nonneg_right (by linarith)
  apply sub_nonneg.mpr
  apply sup'_le
  intro i _
  obtain ⟨lo,hi⟩ := unit i
  nlinarith [mul_nonneg lo (sub_nonneg.mpr hi)]

end
end EvenDegeneracy.Asymptotics
