import Kakeya.CountParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Comparing the top coefficients of the rank inequality in Theorem 1′. -/

namespace Kakeya
open Polynomial Filter Finset
open scoped Topology
noncomputable section

private theorem tail_coeff_le (P Q : Polynomial ℝ) (d : ℕ) (hp : P.natDegree≤d) (hq : Q.natDegree≤d)
    (bounds : ∀ n : ℕ, 0<n → P.eval (n:ℝ) ≤ Q.eval (n:ℝ)) : P.coeff d ≤ Q.coeff d := by
  let B := Q-P
  have db : B.natDegree ≤ d := (natDegree_sub_le ..).trans (max_le hq hp)
  have bpos : 0 ≤ B.leadingCoeff := by
    by_cases dz : B.natDegree=0
    · have h := bounds 1 (by decide)
      have hb : 0 ≤ B.eval (1:ℝ) := by simpa [B] using h
      rw [eq_C_of_natDegree_eq_zero dz,eval_C] at hb
      simpa [leadingCoeff,dz] using hb
    · by_contra! neg
      have h := (B.tendsto_atBot_of_leadingCoeff_nonpos
        (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero dz)) neg.le).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
      have ev : ∀ᶠ n : ℕ in atTop, B.eval (n:ℝ) < 0 := h.eventually (eventually_lt_atBot 0)
      obtain ⟨n,hn,hneg⟩ := ((eventually_ge_atTop 1).and ev).exists
      exact hneg.not_ge (by simpa [B] using bounds n hn)
  have coef : 0 ≤ B.coeff d := by
    obtain lt|eq := lt_or_eq_of_le db
    · rw [coeff_eq_zero_of_natDegree_lt lt]
    · rwa [← eq,coeff_natDegree]
  simpa [B] using coef

private theorem numeric_coefficients (s : ℕ) (q m : ℝ) (hq : 1≤q)
    (h : q*(((q-1)*q)*((q*q)^s/s.factorial)+(q*q)^(s+1)/(s+1).factorial) ≤
      q*m*((2*q-1)^(s+1)/(s+1).factorial) + q^(s+1)*((q-1)*
        (q*(q^s/s.factorial)-q^(s+1)/(s+1).factorial))) :
    q^(2*s+1) ≤ m*(2*q-1)^s := by
  have hf : (0 : ℝ) < s.factorial := by positivity
  have hs : (0 : ℝ) < s+1 := by positivity
  have pos : 0 < q*(2*q-1) := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ s.factorial*(s+1) by positivity)
  rw [Nat.factorial_succ, Nat.cast_mul,Nat.cast_succ] at hmul
  field_simp [hf.ne',hs.ne'] at hmul
  apply (le_of_mul_le_mul_left (a := q*(2*q-1)) ?_ pos)
  rw [show 2*s+1=s+s+1 by omega, pow_succ, pow_add]
  simp only [mul_pow, pow_succ] at hmul
  simp only [pow_zero, one_pow, one_mul, show q*2-1=2*q-1 by ring] at hmul
  nlinarith only [hmul]

/-- A finite rank inequality for every multiplicity r=qk implies the sharp
cardinality bound q^(2s+1)≤m(2q−1)^s, in dimension s+1. -/
theorem density_from_index_counts {s q m : ℕ} (hq : 2≤q)
    (counts : ∀ k : ℕ, 0<k → (testIndices s q (q*k)).card ≤
      m*((2*q-1)*k+s).choose (s+1) + q^(s+1)*(highIndices s q (q*k) ((2*q-1)*k)).card) :
    q^(2*s+1) ≤ m*(2*q-1)^s := by
  let b := 2*q-1
  have hq' : 0<q := by omega
  have hb : 0<b := by dsimp [b]; omega
  let P := C (q:ℝ)*testCountPoly s q
  let Q := C ((q:ℝ)*m)*choosePoly b (s+1) + C ((q:ℝ)^(s+1))*
    (C ((q-1:ℕ):ℝ)*degreeMassPoly s q + C (q:ℝ)*choosePoly q s)
  have pdeg : P.natDegree ≤ s+1 := (natDegree_C_mul_le ..).trans (testCountPoly_degree s q hq')
  have qdeg : Q.natDegree ≤ s+1 := (natDegree_add_le ..).trans (max_le
    ((natDegree_C_mul_le ..).trans (choosePoly_degree b (s+1) hb).le)
    ((natDegree_C_mul_le ..).trans ((natDegree_add_le ..).trans (max_le
      ((natDegree_C_mul_le ..).trans (degreeMassPoly_degree s q hq'))
      ((natDegree_C_mul_le ..).trans ((choosePoly_degree _ _ hq').le.trans (Nat.le_succ s)))))))
  have bound := tail_coeff_le P Q (s+1) pdeg qdeg (by
    intro k hk
    have hr := Nat.mul_pos hq' hk
    have cross := (high_index_bounds s q (q*k) (b*k) hq' hr (Nat.mul_le_mul_right k (by dsimp [b]; omega))).2
    have hc := Nat.mul_le_mul_left q (counts k hk)
    rw [Nat.mul_add,← Nat.mul_assoc q m,show q*(q^(s+1)*(highIndices s q (q*k) (b*k)).card) =
        q^(s+1)*(q*(highIndices s q (q*k) (b*k)).card) by ring] at hc
    have score := hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (q^(s+1)) cross) _)
    simp only [P,Q,eval_add,eval_mul,eval_C,testCountPoly_eval s q k hq' hk,degreeMassPoly_eval s q k hq' hk,
      choosePoly_eval b (s+1) k hb hk, choosePoly_eval q s k hq' hk,show b*k+(s+1)-1=b*k+s by omega]
    exact_mod_cast score)
  have zero : (choosePoly q s).coeff (s+1)=0 := coeff_eq_zero_of_natDegree_lt (by rw [choosePoly_degree _ _ hq']; omega)
  simp only [P,Q,coeff_add,coeff_C_mul,choosePoly_coeff b (s+1) hb, testCountPoly_coeff _ _ hq',
    degreeMassPoly_coeff _ _ hq',zero,mul_zero,add_zero] at bound
  dsimp [b] at bound
  have realBound := numeric_coefficients s (q:ℝ) (m:ℝ) (by exact_mod_cast (show 1≤q by omega))
    (by simpa only [Nat.cast_mul,Nat.cast_sub (show 1≤q by omega), Nat.cast_one,
      Nat.cast_sub (show 1≤2*q by omega),Nat.cast_ofNat] using bound)
  have castb : ((2*q-1 : ℕ) : ℝ) = 2*(q:ℝ)-1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [← castb] at realBound
  exact_mod_cast realBound

end
end Kakeya
