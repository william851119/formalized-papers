import EvenDegeneracy.Random.Events
import EvenDegeneracy.Random.Mask

namespace EvenDegeneracy.Random
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {I X Y : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]

theorem close_map {ε : ℝ} (small : ε<1) {P Q : Law X} (h : Close ε P Q) (f : X → Y) :
    Close ε (push P f) (push Q f) := by
  have fact (y) := event_bounds P Q h (fun x => f x=y)
  apply close_of_mul_bounds small
  · intro y; simpa only [prob_push] using (fact y).1
  · intro y
    rw [prob_push,prob_push]
    have gt : 0<1-ε := by linarith
    have ratio := (fact y).2
    rwa [←div_eq_inv_mul,le_div_iff₀ gt,mul_comm] at ratio

/-- Conditioning two close laws on the same observed event costs a second
factor of 1−ε in the likelihood ratio. -/
theorem close_condition_laws {ε : ℝ} (small : ε<1/2) {P Q : Law X} (h : Close ε P Q)
    (E : X → Prop) (p : 0<prob P E) (q : 0<prob Q E) :
    Close (2*ε) (condition P E p) (condition Q E q) := by
  have factor : 0<1-ε := by linarith
  have ratio := event_bounds P Q h E
  have inverse : (1-ε)*prob P E ≤ prob Q E := by
    have hi := ratio.2
    rwa [←div_eq_inv_mul,le_div_iff₀ factor,mul_comm] at hi
  have mass (x) : (1-ε)*Q.mass x≤P.mass x ∧ (1-ε)*P.mass x≤Q.mass x := by
    have bounds := event_bounds P Q h (fun y => y=x)
    simp [prob] at bounds
    have hi := bounds.2
    rw [←div_eq_inv_mul,le_div_iff₀ factor,mul_comm] at hi
    exact ⟨bounds.1,hi⟩
  have scaled {x y u v : ℝ} (hu : 0<u) (hv : 0<v) (hx : 0≤x)
      (low : (1-ε)*x≤y) (den : (1-ε)*v≤u) : (1-2*ε)*(x/u)≤y/v := by
    rw [←mul_div_assoc,div_le_div_iff₀ hu hv]
    calc
      _ ≤ ((1-ε)*x)*((1-ε)*v) := by nlinarith [mul_nonneg (sq_nonneg ε) (mul_nonneg hx hv.le)]
      _ ≤ _ := mul_le_mul low den (mul_nonneg factor.le hv.le) (le_trans (mul_nonneg factor.le hx) low)
  apply close_of_mul_bounds (by linarith)
  · intro x
    by_cases inE : E x
    · simpa [condition,inE] using scaled q p (Q.nonneg x) (mass x).1 inverse
    · simp [condition,inE]
  · intro x
    by_cases inE : E x
    · simpa [condition,inE] using scaled p q (P.nonneg x) (mass x).2 ratio.1
    · simp [condition,inE]

abbrev fair (I : Type*) [Fintype I] [DecidableEq I] := iidBits (1/2) (by norm_num) (by norm_num) I

theorem fair_mass (x : I → Bit) : (fair I).mass x=1/(2:ℝ)^Fintype.card I := by
  have half (b : Bit) : bitMass (1/2) b=1/2 := by unfold bitMass; split <;> norm_num
  change (∏ i, bitMass (1/2) (x i)) = _
  simp only [half,prod_const,card_univ]
  simp [one_div]

theorem uniform_iff_close_fair {ε : ℝ} (small : ε<1) (P : Law (I → Bit)) :
    UniformBits ε P ↔ Close ε P (fair I) := by
  have pos : 0<1-ε := by linarith
  constructor
  · intro uniform
    apply close_of_mul_bounds small
    · intro x; simpa [fair_mass,div_eq_mul_inv] using (uniform x).1
    · intro x
      rw [fair_mass]
      have h := (uniform x).2
      rw [div_eq_mul_inv,mul_comm,←div_eq_mul_inv,le_div_iff₀ pos,mul_comm] at h
      simpa [one_div] using h
  · intro cl x
    have h := event_bounds P (fair I) cl (fun y => y=x)
    have atom (Q : Law (I → Bit)) : prob Q (fun y => y=x)=Q.mass x := by
      classical
      unfold prob
      calc
        _ = _ := sum_eq_single x (fun j _ ne => if_neg ne) (fun off => (off (mem_univ _)).elim)
        _ = Q.mass x := if_pos rfl
    rw [atom,atom,fair_mass] at h
    simpa [div_eq_mul_inv] using h

/-- The parity rows queried in a fresh block retain pointwise uniformity
after the old rows have been fixed. The complement contains every fresh row. -/
theorem fresh_rows_uniform {ε : ℝ} (small : ε<1/2) (P : Law (I → Bit)) (unif : UniformBits ε P)
    (old : Finset I) (v : old → Bit) (live : 0<prob P (fun x => inside old x=v)) :
    UniformBits (2*ε) (push (condition P (fun x => inside old x=v) live) (outside old)) := by
  have pos : 0<prob (fair I) (fun x => inside old x=v) := by
    rw [←prob_push,iid_inside,fair_mass]
    positivity
  have cl := (uniform_iff_close_fair (by linarith) P).mp unif
  have compare := close_condition_laws small cl (fun x => inside old x=v) live pos
  have out := close_map (by linarith : 2*ε<1) compare (outside old)
  rw [condition_coordinates] at out
  exact (uniform_iff_close_fair (by linarith) _).mpr out

end
end EvenDegeneracy.Random
