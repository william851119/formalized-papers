import CliquePowers.EntropyMap

namespace CliquePowers.Entropy
open Finset Real
noncomputable section
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Weighted logarithmic sum bound, allowing zero weights off the support. -/
theorem log_partition (P : Law α) (w : α → ℝ) (nonneg : ∀ a, 0≤w a)
    (abs : ∀ a, 0<P.mass a → 0<w a) :
    nats P + ∑ a, P.mass a * log (w a) ≤ log (∑ a, w a) := by
  obtain ⟨a,ha⟩ := support_nonempty P
  have pos : 0 < ∑ a, w a := (abs a ((mem_support P a).mp ha)).trans_le
    (single_le_sum (fun i _ => nonneg i) (mem_univ _))
  let Z := ∑ a, w a
  let Q : Law α := ⟨fun i => w i * Z⁻¹,fun i => mul_nonneg (nonneg i) (inv_pos.mpr pos).le,
    by rw [←sum_mul]; exact mul_inv_cancel₀ pos.ne'⟩
  have cap := (gibbs P Q (fun i h => mul_pos (abs i h) (inv_pos.mpr pos))).1
  have id (i : α) : P.mass i * log (Q.mass i) = P.mass i * log (w i) - P.mass i * log Z := by
    rcases (P.nonneg i).eq_or_lt with e|h
    · simp [←e]
    · change P.mass i * log (w i*Z⁻¹) = _
      rw [log_mul (abs i h).ne' (inv_ne_zero pos.ne'), log_inv]; ring
  simp_rw [id] at cap
  rw [sum_sub_distrib,←sum_mul,P.total,one_mul] at cap
  linarith

theorem push_mass_pos_of (P : Law α) (f : α → β) {a : α} (h : 0<P.mass a) :
    0 < (push P f).mass (f a) := by
  classical
  rw [push_mass]
  have hl := single_le_sum (s:=univ) (f:=fun x => if f x=f a then P.mass x else 0)
    (fun x _ => by split <;> simp [P.nonneg]) (mem_univ a)
  exact h.trans_le (by simpa only [if_true] using hl)

theorem push_mass_pos_iff (P : Law α) (f : α → β) (b : β) :
    0 < (push P f).mass b ↔ ∃ a, f a=b ∧ 0<P.mass a := by
  classical
  refine ⟨?_,?_⟩
  · intro pos
    by_contra! no
    have zero (a : α) : (if f a=b then P.mass a else 0)=0 := by
      split
      · rename_i h; exact le_antisymm (no a h) (P.nonneg a)
      · rfl
    simp [push_mass,zero] at pos
  · rintro ⟨a,rfl,ha⟩
    exact push_mass_pos_of P f ha

/-- Given the first observation, the second takes values in its allowed
finite set. The conditional entropy is bounded by the mean log cardinality. -/
theorem given_le_fiber (P : Law α) (T : α → β) (X : α → γ) (allow : β → Finset γ)
    (possible : ∀ a, 0 < P.mass a → X a ∈ allow (T a)) :
    given P X T ≤ ∑ a, P.mass a * log (allow (T a)).card := by
  classical
  let M := push P T
  let J := push P (fun a => (T a,X a))
  let w (v : β × γ) := if v.2 ∈ allow v.1 then M.mass v.1 / (allow v.1).card else 0
  have nonneg (v) : 0≤w v := by
    dsimp [w]; split
    · exact div_nonneg (M.nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl
  have wpos (a : α) (h : 0<P.mass a) : 0 < w (T a,X a) := by
    have cpos : 0<((allow (T a)).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,possible a h⟩)
    simpa [w,possible a h,M] using div_pos (push_mass_pos_of P T h) cpos
  have feasible (v) (h : 0 < J.mass v) : 0 < w v := by
    obtain ⟨a,rfl,ha⟩ := (push_mass_pos_iff P (fun a => (T a,X a)) v).mp h
    exact wpos a ha
  have cap : (∑ v, w v) ≤ 1 := by
    rw [Fintype.sum_prod_type,← M.total]
    apply sum_le_sum
    intro t _
    by_cases hz : (allow t).card = 0
    · simpa [w,hz] using M.nonneg t
    · simp only [w,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
      field_simp
      exact le_rfl
  obtain ⟨a,ha⟩ := support_nonempty J
  have wp := (feasible a ((mem_support J a).mp ha)).trans_le
    (single_le_sum (s:=univ) (fun v _ => nonneg v) (mem_univ a))
  have rhs := (log_partition J w nonneg feasible).trans
    (log_nonpos wp.le cap)
  have id (a : α) : P.mass a * log (w (T a,X a)) =
      P.mass a * log (M.mass (T a))-P.mass a * log (allow (T a)).card := by
    rcases (P.nonneg a).eq_or_lt with e|h
    · simp [←e]
    · have pos : 0<((allow (T a)).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,possible a h⟩)
      simp [w,possible a h,log_div (push_mass_pos_of P T h).ne' pos.ne',mul_sub,M]
  change nats J-nats M ≤ _
  change nats J + (∑ a, (push P (fun a => (T a,X a))).mass a * (fun y => log (w y)) a) ≤ 0 at rhs
  rw [push_expect] at rhs
  simp_rw [id] at rhs
  rw [sum_sub_distrib] at rhs
  have e : nats M = -(∑ a, P.mass a*log (M.mass (T a))) := nats_push P T
  linarith

/-- Claim 2 and the local estimate in Appendix (7) use this weighted
conditional support bound with the relevant graph or hypergraph fibers. -/
theorem power_fiber (P : Law α) (T : α → β) (X : α → γ) (allow : β → Finset γ)
    (possible : ∀ a, 0 < P.mass a → X a ∈ allow (T a)) (p : ℝ) (hp : 0<p) :
    nats (push P T) + p*given P X T ≤ log (∑ t, ((allow t).card:ℝ)^p) := by
  have positive (a : α) (h : 0<P.mass a) : 0<((allow (T a)).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_,possible a h⟩)
  have cap := log_partition (push P T) (fun t => ((allow t).card:ℝ)^p)
    (fun t => rpow_nonneg (Nat.cast_nonneg _) _) (fun t ht => by
      obtain ⟨a,rfl,ha⟩ := (push_mass_pos_iff P T t).mp ht
      exact rpow_pos_of_pos (positive a ha) _)
  have eq : (∑ t, (push P T).mass t * log (((allow t).card:ℝ)^p)) =
      p*∑ a, P.mass a * log (allow (T a)).card := by
    rw [push_expect _ _ (fun t => log (((allow t).card:ℝ)^p)),mul_sum]
    apply sum_congr rfl
    intro a _
    rcases (P.nonneg a).eq_or_lt with e|h
    · simp [←e]
    · rw [log_rpow (positive a h)]; ring
  rw [eq] at cap
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (given_le_fiber P T X allow possible) hp.le) _).trans cap

end
end CliquePowers.Entropy
