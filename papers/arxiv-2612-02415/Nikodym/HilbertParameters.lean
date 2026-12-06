import Nikodym.HilbertGrowth
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Uniform binomial and multiplicity estimates in the dense branch of Lemma 2.2. -/

open Finset
open scoped BigOperators
namespace Nikodym

private theorem cast_choose_prod (a d : ℕ) :
    (d.factorial : ℝ) * (a+d).choose d = ∏ i ∈ range d, ((a:ℝ)+1+i) := by
  exact_mod_cast ((Nat.ascFactorial_eq_factorial_mul_choose a d).symm.trans
    (Nat.ascFactorial_eq_prod_range (a+1) d))

private theorem choose_ratio_le {a b : ℕ} (hab : a ≤ b) (d : ℕ) :
    ((b+d).choose d : ℝ) / (a+d).choose d ≤ (1+(b-a:ℝ)/(a+1))^d := by
  let u : ℝ := 1+(b-a:ℝ)/(a+1)
  have hgap : 0 ≤ (b-a:ℝ) := by exact_mod_cast (sub_nonneg_of_le (by exact_mod_cast hab : (a:ℝ)≤b))
  have fac (i : ℕ) : (b:ℝ)+1+i ≤ u*((a:ℝ)+1+i) := by
    have hx : (0:ℝ) < a+1 := by positivity
    have diff : u*((a:ℝ)+1+i) - ((b:ℝ)+1+i) = (b-a:ℝ)*i/(a+1) := by
      unfold u; field_simp; ring
    exact sub_nonneg.mp (diff ▸ div_nonneg (mul_nonneg hgap (by positivity)) hx.le)
  have hh := Finset.prod_le_prod (s := range d) (fun i _ => by positivity : ∀ i ∈ range d, 0 ≤ (b:ℝ)+1+i)
    (fun i _ => fac i)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← cast_choose_prod, ← cast_choose_prod] at hh
  have pos : (0:ℝ) < (a+d).choose d := by exact_mod_cast Nat.choose_pos (Nat.le_add_left d a)
  apply (div_le_iff₀ pos).mpr
  apply le_of_mul_le_mul_left (a := (d.factorial:ℝ)) _ (by positivity)
  simpa [mul_left_comm, mul_assoc] using hh

/-- Explicit constant for the linear term of (1+x)^d on 0≤x≤d+2. -/
def growthFactor (d : ℕ) := d*(d+3)^(d-1)

private theorem bounded_pow (d : ℕ) {x : ℝ} (hx : 0 ≤ x) (hl : x ≤ d+2) :
    (1+x)^d ≤ 1+(growthFactor d:ℝ)*x := by
  have h := abs_pow_sub_pow_le (a := 1+x) (b := (1:ℝ)) (n := d)
  have hm : max |1+x| |(1:ℝ)| ≤ d+3 := by
    rw [abs_of_nonneg (by linarith), abs_one]
    exact max_le (by linarith) (by linarith only [Nat.cast_nonneg (α := ℝ) d])
  have hpow := pow_le_pow_left₀ (show 0 ≤ max |1+x| |(1:ℝ)| from (abs_nonneg _).trans (le_max_left _ _)) hm (d-1)
  simp only [one_pow, add_sub_cancel_left, abs_of_nonneg hx] at h
  have := (le_abs_self ((1+x)^d-1)).trans (h.trans (mul_le_mul_of_nonneg_left hpow (by positivity)))
  simp only [growthFactor, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  linarith only [this, show x * d * ((d:ℝ)+3)^(d-1) = (d * ((d:ℝ)+3)^(d-1))*x by ring]

/-- Ratio estimate for the two degree cutoffs in the paper. -/
theorem dense_binomial_ratio {q n d : ℕ} (hq : 2 ≤ q) (hn : 0<n) (hd : 1 ≤ d)
    (hnq : n ≤ q+1) :
    ((q*(n-1)+(q-1)*d+d).choose d : ℝ) / (((q-1)*n-1)+d).choose d ≤
      1+(growthFactor d:ℝ)*((d:ℝ)+2)/n := by
  let a := (q-1)*n-1
  let b := q*(n-1)+(q-1)*d
  have hn1 : n-1+1=n := by omega
  have hq1 : q-1+1=q := by omega
  have ha : a+1=(q-1)*n := Nat.sub_one_add_one_eq_of_pos (Nat.mul_pos (by omega) hn)
  have separate : b+1 = (q-1)*n + n + (q-1)*(d-1) := by
    unfold b
    have hd1 : d-1+1=d := by omega
    nlinarith [congrArg (fun x => q*x) hn1, congrArg (fun x => x*n) hq1,
      congrArg (fun x => (q-1)*x) hd1]
  have hab : a ≤ b := by omega
  let x : ℝ := (b-a:ℝ)/(a+1)
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hab)) (by positivity)
  have xr : x * n ≤ d+2 := by
    have eq : b-a = n + (q-1)*(d-1) := by omega
    have rq : ((q-1:ℕ):ℝ) ≥ 1 := by exact_mod_cast (show 1 ≤ q-1 by omega)
    have rn : (n:ℝ) ≤ 3*(q-1:ℕ) := by exact_mod_cast (show n ≤ 3*(q-1) by omega)
    have aeq : (a:ℝ)+1 = (q-1:ℕ)*(n:ℝ) := by exact_mod_cast ha
    have beq : (b:ℝ)-a = n+((q-1:ℕ):ℝ)*((d-1:ℕ):ℝ) := by
      rw [← Nat.cast_sub hab]; exact_mod_cast eq
    unfold x
    rw [aeq, beq, div_mul_eq_mul_div]
    apply (div_le_iff₀ (mul_pos (by linarith) (by positivity))).mpr
    have e : ((d-1:ℕ):ℝ)+1=d := by exact_mod_cast Nat.sub_add_cancel hd
    nlinarith [mul_le_mul_of_nonneg_right rn (show 0 ≤ (n:ℝ) by positivity),
      congrArg (fun u : ℝ => u*((q-1:ℕ):ℝ)*n) e]
  have hl : x ≤ d+2 := (le_mul_of_one_le_right hx (by exact_mod_cast hn)).trans xr
  have step := (choose_ratio_le hab d).trans (bounded_pow d hx hl)
  have hz : x ≤ ((d:ℝ)+2)/n := (le_div_iff₀ (by positivity)).mpr xr
  exact step.trans (by rw [mul_div_assoc]; gcongr)

/-- The two Hilbert values in the parameter count differ by at most a
multiplicative O_d(1/n) of the lower-degree value. -/
theorem dense_hilbert_gap {E : Type*} [Field E] {q n d : ℕ} (I : Ideal (GridPolynomial E d))
    (hq : 2 ≤ q) (hn : 0<n) (hd : 1≤d) (hnq : n≤q+1) :
    n * hilbertFunctionNat I (q*(n-1)+(q-1)*d) ≤
      (n+growthFactor d*(d+2))*hilbertFunctionNat I ((q-1)*n-1) := by
  let a := (q-1)*n-1
  let b := q*(n-1)+(q-1)*d
  have hab : a ≤ b := by
    have hn1 : n-1+1=n := by omega
    have hq1 : q-1+1=q := by omega
    have sub : q-1 ≤ (q-1)*d := by simpa using Nat.mul_le_mul_left (q-1) hd
    unfold a b
    have lhs : (q-1)*n ≤ q*(n-1)+(q-1)*d+1 := by
      nlinarith [congrArg (fun x => q*x) hn1, congrArg (fun x => x*n) hq1]
    omega
  have hchoose (t : ℕ) : (0:ℝ)<(t+d).choose d := by exact_mod_cast Nat.choose_pos (Nat.le_add_left d t)
  have hg := (div_le_div_iff₀ (hchoose b) (hchoose a)).mp (hilbert_growth I hab)
  have hratio := dense_binomial_ratio hq hn hd hnq
  change ((b+d).choose d : ℝ) / (a+d).choose d ≤ _ at hratio
  have comp : (hilbertFunctionNat I b : ℝ) ≤
      ((b+d).choose d / ((a+d).choose d:ℝ)) * hilbertFunctionNat I a := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (hchoose a)]
    simpa [mul_comm] using hg
  have h := comp.trans (mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _))
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hr : (1+(growthFactor d:ℝ)*(d+2)/n)*hilbertFunctionNat I a =
      ((n+growthFactor d*(d+2):ℕ):ℝ)*hilbertFunctionNat I a/n := by
    push_cast; field_simp
  rw [hr, le_div_iff₀ hn'] at h
  exact_mod_cast (show (n:ℝ)*hilbertFunctionNat I b ≤ _ from (mul_comm _ _).trans_le h)

/-- A uniform threshold and multiplier for a fixed ambient dimension. -/
def denseConstant (d : ℕ) := (growthFactor d*(d+2)*(d+1)+1)*d.factorial

private theorem choose_lower_power (n r : ℕ) :
    n^r ≤ r.factorial * (n+r-1).choose r := by
  simpa only [Nat.ascFactorial_eq_factorial_mul_choose'] using Nat.pow_succ_le_ascFactorial n r

/-- Choose the multiplicity integrally. Large matching size gives n≤q+1;
the strict inequality absorbs every floor without shrinking the exponent. -/
theorem dense_multiplicity_rounded {d r q e m : ℕ} (hr : 1≤r) (hrd : r≤d)
    (hm : 0<m) (dense : denseConstant d*e*q^(r-1) ≤ m) :
    ∃ n : ℕ, n = denseConstant d*e*q^r/m+1 ∧ 0<n ∧ n≤q+1 ∧ n*m ≤ denseConstant d*e*q^r+m ∧
      growthFactor d*(d+2)*((d+1)*e*(q*n)^r) < n*(m*(n+r-1).choose r) := by
  let C := denseConstant d
  let Z := C*e*q^r
  let n := Z/m+1
  have hn : 0<n := Nat.succ_pos _
  have hpow : q^r = q^(r-1)*q := by rw [← pow_succ, Nat.sub_one_add_one_eq_of_pos hr]
  have Hz : Z ≤ m*q := by
    change C*e*q^r ≤ _
    rw [hpow, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ dense
  have hsmall : n ≤ q+1 := by
    exact Nat.add_le_add_right ((Nat.div_le_div_right Hz).trans_eq (Nat.mul_div_cancel_left q hm)) 1
  have hbefore : Z < n*m := by
    change Z < (Z/m+1)*m
    simpa [Nat.mul_comm] using Nat.lt_mul_div_succ Z hm
  have hafter : n*m ≤ Z+m := by
    unfold n
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  refine ⟨n,rfl,hn,hsmall,hafter,?_⟩
  have hfac : r.factorial ≤ d.factorial := Nat.factorial_le hrd
  have hconstant : growthFactor d*(d+2)*(d+1)*r.factorial ≤ C := by
    exact Nat.mul_le_mul (Nat.le_succ _) hfac
  have hl : (growthFactor d*(d+2)*(d+1)*r.factorial)*e*q^r < n*m :=
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hconstant))).trans_lt hbefore
  apply Nat.lt_of_mul_lt_mul_right (a := r.factorial)
  calc
    _ = ((growthFactor d*(d+2)*(d+1)*r.factorial)*e*q^r)*n^r := by rw [mul_pow]; ring
    _ < (n*m)*n^r := Nat.mul_lt_mul_of_pos_right hl (Nat.pow_pos hn)
    _ ≤ (n*m)*(r.factorial*(n+r-1).choose r) := Nat.mul_le_mul_left _ (choose_lower_power n r)
    _ = _ := by ring

theorem dense_multiplicity {d r q e m : ℕ} (hr : 1≤r) (hrd : r≤d)
    (hm : 0<m) (dense : denseConstant d*e*q^(r-1) ≤ m) :
    ∃ n : ℕ, 0<n ∧ n≤q+1 ∧ n*m ≤ denseConstant d*e*q^r+m ∧
      growthFactor d*(d+2)*((d+1)*e*(q*n)^r) < n*(m*(n+r-1).choose r) := by
  obtain ⟨n,_,h⟩ := dense_multiplicity_rounded hr hrd hm dense
  exact ⟨n,h⟩

end Nikodym
