import EvenDegeneracy.ConditionalRows

namespace EvenDegeneracy.Random
open Finset CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y]

/-- A conditional law may be computed directly on the observable when
the conditioning event is determined by that observable. -/
theorem push_condition_on (P : Law Ω) (f : Ω → X) (E : X → Prop)
    (live : 0<prob P (fun x => E (f x))) :
    push (condition P (fun x => E (f x)) live) f =
      condition (push P f) E (by rwa [prob_after_push]) := by
  apply Law.ext_mass
  intro x
  rw [prob_push,prob_condition]
  change _ = (if E x then (push P f).mass x else 0)/_
  rw [prob_after_push,prob_push]
  congr 1
  by_cases good : E x
  · rw [if_pos good]
    apply congrArg (prob P)
    funext o
    exact propext ⟨And.left,fun h => ⟨h,h ▸ good⟩⟩
  · rw [if_neg good]
    have off (o) : ¬(f o=x ∧ E (f o)) := fun h => good (h.1 ▸ h.2)
    simp [prob,off]

theorem prob_rectangle (P : Law X) (Q : Law Y) (E : X → Prop) (F : Y → Prop) :
    prob (independentPair P Q) (fun z => E z.1 ∧ F z.2)=prob P E * prob Q F := by
  simp only [prob,independentPair,Fintype.sum_prod_type,sum_mul,mul_sum]
  rw [sum_comm (s:=(univ : Finset Y))]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases e : E x <;> by_cases f : F y <;> simp [e,f]

/-- Section 5.4. Once the exterior edges are fixed, the records of the
two sides are separate events in their respective graph coordinates. -/
theorem product_after_records (P : Law X) (Q : Law Y) (E : X → Prop) (F : Y → Prop)
    (p : 0<prob P E) (q : 0<prob Q F) :
    condition (independentPair P Q) (fun z => E z.1 ∧ F z.2)
      (by rw [prob_rectangle]; exact mul_pos p q) =
      independentPair (condition P E p) (condition Q F q) := by
  apply Law.ext_mass
  rintro ⟨x,y⟩
  simp only [condition,prob_rectangle]
  simp only [independentPair]
  by_cases e : E x <;> by_cases f : F y <;> simp [e,f,div_mul_div_comm]

theorem close_masses {r : ℝ} (hr : r<1) {M N : Law X} (cl : Close r M N) (x : X) :
    (1-r)*N.mass x≤M.mass x ∧ (1-r)*M.mass x≤N.mass x := by
  have bounds := event_bounds M N cl (fun y => y=x)
  simp [prob] at bounds
  have h := bounds.2
  rw [←div_eq_inv_mul,le_div_iff₀ (by linarith),mul_comm] at h
  exact ⟨bounds.1,h⟩

theorem close_product {ε δ : ℝ} (pos : 0≤ε) (pos' : 0≤δ) (small : ε+δ<1)
    {P P' : Law X} {Q Q' : Law Y} (p : Close ε P P') (q : Close δ Q Q') :
    Close (ε+δ) (independentPair P Q) (independentPair P' Q') := by
  have compose {x y a b : ℝ} (hx : 0≤x) (hy : 0≤y) (ha : 0≤a) (lo : (1-ε)*x≤a) (hi : (1-δ)*y≤b) :
      (1-(ε+δ))*(x*y)≤a*b := by
    calc
      _ ≤ ((1-ε)*x)*((1-δ)*y) := by nlinarith [mul_nonneg (mul_nonneg pos pos') (mul_nonneg hx hy)]
      _ ≤ _ := mul_le_mul lo hi (mul_nonneg (by linarith) hy) ha
  apply close_of_mul_bounds small
  · rintro ⟨x,y⟩
    exact compose (P'.nonneg x) (Q'.nonneg y) (P.nonneg x) (close_masses (by linarith) p x).1 (close_masses (by linarith) q y).1
  · rintro ⟨x,y⟩
    exact compose (P.nonneg x) (Q.nonneg y) (P'.nonneg x) (close_masses (by linarith) p x).2 (close_masses (by linarith) q y).2

end
end EvenDegeneracy.Random
