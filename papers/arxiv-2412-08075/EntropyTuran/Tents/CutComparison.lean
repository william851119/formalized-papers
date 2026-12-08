import EntropyTuran.Tents.CutLimit
import EntropyTuran.Tents.RatioComparison
import EntropyTuran.Tents.TentBound
import Mathlib.Data.Nat.Factorial.BigOperators

namespace EntropyTuran.Tents
open CliquePowers CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section

def benchmark (a j : ℕ) : ℝ := (a+j+1 : ℕ)

theorem benchmark_product (a n : ℕ) :
    (∏ j ∈ range n, benchmark a j) = ((a+n).descFactorial n : ℝ) := by
  rw [Nat.add_descFactorial_eq_ascFactorial,Nat.ascFactorial_eq_prod_range,Nat.cast_prod]
  apply prod_congr rfl
  intro j _
  simp [benchmark,Nat.add_right_comm]

theorem benchmark_quotients (a m : ℕ) :
    (∏ j ∈ range m, benchmark a j/(benchmark a m-benchmark a j)) = ((a+m).choose m : ℝ) := by
  have denom : (∏ j ∈ range m,(benchmark a m-benchmark a j)) = (m.factorial:ℝ) := by
    calc
      _ = ∏ j ∈ range m, ((m-j:ℕ):ℝ) := prod_congr rfl (by
        intro j hj
        simp only [benchmark,Nat.cast_add_one,Nat.cast_add,Nat.cast_sub (mem_range.mp hj).le]
        ring)
      _ = _ := by rw [←Nat.cast_prod,←Nat.descFactorial_eq_prod_range,Nat.descFactorial_self]
  rw [prod_div_distrib,benchmark_product,denom,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  field_simp [Nat.factorial_ne_zero]

variable {V : Type*} [Fintype V] [DecidableEq V] {k r : ℕ} {G : Finset (Finset V)}

theorem cut_limit_at (P : Law (Ordered G k)) (symm : Spectral.Symmetric P) (t : ℕ) (le : t < k)
    {a : ℕ} (pos : 0 < a) (cap : CutMultiplicity G (k-1-t) t a) :
    (∀ j < t, ratio P (j+1) < ratio P (t+1)) ∧
    (∏ j ∈ range t, ratio P (j+1)/(ratio P (t+1)-ratio P (j+1))) ≤ a := by
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt le)
  have eq : k=c+t+1 := by omega
  clear hc
  subst k
  rw [show c+t+1-1-t=c by omega] at cap
  exact cut_limit (c:=c) (i:=t) P symm pos cap

theorem comparison_from_cutoffs (P : Law (Ordered G k)) (symm : Spectral.Symmetric P) (j : Fin k)
    (rk : k ≤ r) (caps : ∀ t, 0 < t → t < k → CutMultiplicity G (k-1-t) t ((r-k+t).choose t)) :
    exp (Spectral.logScore 1 j P) ≤ (r.descFactorial k : ℝ)/(r:ℝ)^k := by
  obtain ⟨n,kn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt j.isLt)
  subst k
  let a := r-(n+1)
  let y (j : ℕ) := ratio P (j+1)
  have top (t : ℕ) (tp : 0 < t) (le : t ≤ n) :
      (∀ j < t,y j < y t) ∧ (∏ j ∈ range t, y j/(y t-y j)) ≤ ((a+t).choose t : ℝ) := by
    have room : t < n+1 := by omega
    exact cut_limit_at P symm t room (Nat.choose_pos (by omega)) (caps t tp room)
  have result := lemma7_5 n y (benchmark a) (fun _ _ => ratio_positive P _)
    (fun j _ => by simp [benchmark]; positivity)
    (fun u v lt le => (top v (by omega) le).1 u lt)
    (fun u v lt _ => by simp [benchmark]; omega) (fun t le => by
      rcases Nat.eq_zero_or_pos t with rfl|pos
      · simp
      · exact (top t pos le).2.trans_eq (benchmark_quotients a t).symm)
  have yn : y n = 1 := ratio_last P
  have za : a+(n+1)=r := by dsimp [a]; omega
  have zn : benchmark a n = (r:ℝ) := congrArg Nat.cast (show a+n+1=r by omega)
  have rp : (r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [yn,zn] at result
  rw [←ratio_product P symm j]
  change (∏ j ∈ range (n+1), y j) ≤ _
  calc
    _ = ∏ j ∈ range n,y j := by rw [prod_range_succ,yn,mul_one]
    _ ≤ _ := result
    _ = _ := by
      have total := benchmark_product a (n+1)
      rw [prod_range_succ,zn,za] at total
      rw [←total,pow_succ]
      simp only [one_div,inv_pow]
      field_simp

/-- Section 7.2's alternative proof of Theorem 7.1, via the cutoff forests
and the comparison sequence 1,2,…,k. -/
theorem theorem7_1_second (P : Law (Ordered G k)) (symm : Spectral.Symmetric P) (j : Fin k)
    (uni : Uniform G k) (free : TwoTentFree G k) :
    exp (Spectral.logScore 1 j P) ≤ (k.factorial:ℝ)/(k:ℝ)^k := by
  rw [←Nat.descFactorial_self]
  apply comparison_from_cutoffs P symm j le_rfl
  intro t _ ht
  simp only [Nat.sub_self,Nat.zero_add,Nat.choose_self]
  have eq : k-1-t+t+1=k := by omega
  apply free_cutMultiplicity <;> rwa [eq]

end
end EntropyTuran.Tents
