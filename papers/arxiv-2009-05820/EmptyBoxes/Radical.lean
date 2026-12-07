import EmptyBoxes.Basic

namespace EmptyBoxes

/-- Read the lowest `k` base-`p` digits in reverse, including leading zeroes. -/
def reverseDigits (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => x%p * p^k + reverseDigits p k (x/p)

theorem reverseDigits_lt {p : ℕ} (hp : 0<p) (k x : ℕ) :
    reverseDigits p k x < p^k := by
  induction k generalizing x with
  | zero => simp [reverseDigits]
  | succ k ih =>
    have high := Nat.mod_lt x hp
    calc
      _ < x%p * p^k + p^k := Nat.add_lt_add_left (ih (x/p)) _
      _ = (x%p+1)*p^k := by ring
      _ ≤ p^(k+1) := by rw [pow_succ']; gcongr; omega

theorem reverseDigits_mod (p k x : ℕ) :
    reverseDigits p k (x%p^k) = reverseDigits p k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [reverseDigits,pow_succ' p k,Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,ih]

theorem reverseDigits_add (p m k x : ℕ) :
    reverseDigits p (m+k) x = reverseDigits p m x * p^k + reverseDigits p k (x/p^m) := by
  induction m generalizing x with
  | zero => simp [reverseDigits]
  | succ m ih =>
    rw [Nat.succ_add,reverseDigits,ih,reverseDigits,pow_add,pow_succ' p m,←Nat.div_div_eq_div_mul]
    ring

theorem reverseDigits_reverse {p : ℕ} (hp : 0<p) (k x : ℕ) :
    reverseDigits p k (reverseDigits p k x) = x%p^k := by
  induction k generalizing x with
  | zero => simp [reverseDigits,Nat.mod_one]
  | succ k ih =>
    let r := reverseDigits p k (x/p)
    have hr : r<p^k := reverseDigits_lt hp _ _
    rw [reverseDigits_add p k 1,reverseDigits]
    change reverseDigits p k (x%p*p^k+r)*p^1 +
      reverseDigits p 1 ((x%p*p^k+r)/p^k) = _
    have hmod : (x%p*p^k+r)%p^k = r := by simp [Nat.add_mod, Nat.mod_eq_of_lt hr]
    have hdiv : (x%p*p^k+r)/p^k = x%p := by
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ (pow_pos hp _),Nat.div_eq_of_lt hr,zero_add]
    rw [← reverseDigits_mod p k (x%p*p^k+r),hmod,hdiv]
    simp only [reverseDigits,pow_one,pow_zero,mul_one,add_zero,Nat.mod_mod]
    rw [show reverseDigits p k r = x/p%p^k from ih (x/p),pow_succ' p k,Nat.mod_mul]
    ring

/-- The Halton radical inverse, computed exactly as a terminating rational. -/
def radical (p : ℕ) (hp : 1<p) (x : ℕ) : ℚ :=
  if _hx : x=0 then 0 else ((x%p : ℕ) + radical p hp (x/p))/(p:ℚ)
termination_by x
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _hx) hp

theorem radical_step {p : ℕ} (hp : 1<p) (x : ℕ) :
    radical p hp x = ((x%p : ℕ) + radical p hp (x/p))/(p:ℚ) := by
  by_cases hx : x=0
  · subst x; simp [radical]
  · conv_lhs => rw [radical, dif_neg hx]

theorem radical_range {p : ℕ} (hp : 1<p) (x : ℕ) :
    0≤radical p hp x ∧ radical p hp x<1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x=0
    · subst x; simp [radical]
    have prev := ih (x/p) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) hp)
    have pp : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
    have digit : ((x%p:ℕ):ℚ)+1 ≤ p := by exact_mod_cast Nat.mod_lt x (by omega : 0<p)
    rw [radical_step hp x]
    exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) prev.1) pp.le,(div_lt_one pp).mpr (by linarith)⟩

theorem radical_prefix {p : ℕ} (hp : 1<p) (k x : ℕ) :
    (p:ℚ)^k * radical p hp x = reverseDigits p k x + radical p hp (x/p^k) := by
  induction k generalizing x with
  | zero => simp [reverseDigits]
  | succ k ih =>
    have pp : (p:ℚ)≠0 := by exact_mod_cast (show p≠0 by omega)
    rw [radical_step hp x,pow_succ,reverseDigits,pow_succ' p k,←Nat.div_div_eq_div_mul]
    push_cast
    field_simp
    linear_combination ih (x/p)

theorem radical_cell {p : ℕ} (hp : 1<p) (k x a : ℕ) :
    ((a:ℝ)/(p:ℝ)^k ≤ (radical p hp x:ℝ) ∧
      (radical p hp x:ℝ)<(a+1:ℝ)/(p:ℝ)^k) ↔ reverseDigits p k x = a := by
  have base : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have hPrefix : (p:ℝ)^k * (radical p hp x:ℝ) =
      reverseDigits p k x + (radical p hp (x/p^k):ℝ) := by exact_mod_cast radical_prefix hp k x
  have tail := radical_range hp (x/p^k)
  have t0 : (0:ℝ) ≤ radical p hp (x/p^k) := by exact_mod_cast tail.1
  have t1 : (radical p hp (x/p^k):ℝ)<1 := by exact_mod_cast tail.2
  rw [div_le_iff₀ (pow_pos base k),lt_div_iff₀ (pow_pos base k),mul_comm _ ((p:ℝ)^k),hPrefix]
  constructor
  · rintro ⟨lo,hi⟩
    have h1 : (a:ℝ)<reverseDigits p k x+1 := by linarith
    have h2 : (reverseDigits p k x:ℝ)<a+1 := by linarith
    have hn1 : a<reverseDigits p k x+1 := by exact_mod_cast h1
    have hn2 : reverseDigits p k x<a+1 := by exact_mod_cast h2
    omega
  · rintro rfl
    exact ⟨by linarith,by linarith⟩

end EmptyBoxes
