import CliquePowers.GraphOptimum
import CliquePowers.OrderedProfile
import CliquePowers.SmallPower
import CliquePowers.Parameter

namespace CliquePowers
open Finset Real
noncomputable section

private theorem falling_first (u : ℝ) (k : ℕ) :
    falling u (k+1)=u*falling (u-1) k := by
  unfold falling
  rw [prod_range_succ']
  simp only [Nat.cast_zero,sub_zero,Nat.cast_add_one]
  rw [mul_comm]
  congr 1
  apply prod_congr rfl
  intro i _
  ring

private theorem ratio_first (k : ℕ) (p u : ℝ) (hu : u≠0) :
    graphRatio (k+1) p u = falling (u-1) k/((k+1).factorial*(u-1)^p) := by
  rw [graphRatio,realChoose,falling_first]
  field_simp

/-- Claim 3. The upper bound on the first coordinate forces the second
coordinate past the real maximizer's decreasing branch. -/
theorem claim3 {t : ℕ} {p s u n : ℝ} (ht : 3≤t) (peak : Peak (graphRatio t p) ((t:ℝ)-1) s)
    (su : s≤u) (x : ℕ → ℝ) (one : ∀ i, i<t → 1≤x i)
    (step : ∀ i, i+1<t → x (i+1)+1≤x i) (budget : x 0 ≤ n)
    (many : n * falling (u-1) (t-1) < profileBlock x 0 t) : n*(u-1)^p < x 0*(x 1)^p := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
  change n * falling (u-1) k < profileBlock x 0 (k+1) at many
  have kp : 0<(k:ℝ) := Nat.cast_pos.mpr (by omega)
  have ku : (k:ℝ)<u := by
    have h := peak.interior
    push_cast at h
    linarith
  have x0 : 0<x 0 := zero_lt_one.trans_le (one 0 (by omega))
  have x1 : (k:ℝ)≤x 1 := by
    have h := profile_minimum one step (by omega : 1<k+1)
    push_cast at h
    linarith
  have termU : 0<falling (u-1) k := by
    apply prod_pos
    intro i hi
    have le : (i:ℝ)+1≤k := by exact_mod_cast mem_range.mp hi
    linarith
  have cap : profileBlock x 0 (k+1) ≤ x 0 * falling (x 1) k := by
    unfold profileBlock falling
    simp only [zero_add,prod_range_succ' (f:=x) (n:=k)]
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ x0.le
    apply prod_le_prod
    · intro i hi
      exact zero_le_one.trans (one _ (by have := mem_range.mp hi; omega))
    · intro i hi
      have gap := profile_gap step (a:=1) (b:=i+1) (by omega) (by have := mem_range.mp hi; omega)
      push_cast at gap
      linarith
  have count := many.trans_le cap
  have xu : u < x 1+1 := by
    by_contra! bad
    have le : falling (x 1) k ≤ falling (u-1) k := by
      apply prod_le_prod
      · intro i hi
        have h : (i:ℝ)≤k := by exact_mod_cast (mem_range.mp hi).le
        linarith
      · intro i _
        linarith
    exact count.not_ge ((mul_le_mul_of_nonneg_left le x0.le).trans
      (mul_le_mul_of_nonneg_right budget termU.le))
  have xu0 : 0<x 1 := kp.trans_le x1
  have u1 : 0<u-1 := by
    have k2 : (2:ℝ)≤k := by exact_mod_cast (by omega : 2≤k)
    linarith
  have dec := peak.decreasing su (su.trans xu.le) xu
  rw [ratio_first _ _ _ (by positivity),ratio_first _ _ _ (by linarith : u≠0),add_sub_cancel_right] at dec
  have fact : 0<((k+1).factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have uPow := rpow_pos_of_pos u1 p
  have xPow := rpow_pos_of_pos xu0 p
  have cross := (div_lt_div_iff₀ (mul_pos fact xPow) (mul_pos fact uPow)).mp dec
  have adj : falling (x 1) k * (u-1)^p < falling (u-1) k * (x 1)^p := by
    apply (mul_lt_mul_iff_left₀ fact).mp
    nlinarith only [cross]
  have combined := (mul_lt_mul_of_pos_right count uPow).trans
    (show x 0*falling (x 1) k*(u-1)^p < x 0*falling (u-1) k*(x 1)^p by
      simpa only [mul_assoc] using mul_lt_mul_of_pos_left adj x0)
  exact (mul_lt_mul_iff_left₀ termU).mp (by nlinarith only [combined])

/-- Theorem 4 for a graph on a fixed positive number of vertices. -/
theorem theorem4 {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} {p C s : ℝ}
    (ht : 3≤t) (hp : (t:ℝ)-1<p) (peak : Peak (graphRatio t p) ((t:ℝ)-1) s)
    (budget : (Fintype.card V : ℝ)*(s-1)^p ≤ C^p) (hG : degreeNorm G p≤C) :
    let n := (Fintype.card V : ℝ)
    let u := C/n^(1/p)+1
    (cliqueCount G t : ℝ) ≤ n/u*realChoose u t := by
  classical
  let n : ℝ := Fintype.card V
  let u := C/n^(1/p)+1
  change (cliqueCount G t : ℝ) ≤ n/u*realChoose u t
  have npos : 0<n := Nat.cast_pos.mpr Fintype.card_pos
  have tp : (3:ℝ)≤t := by exact_mod_cast ht
  have pp : 0<p := by linarith
  have c0 : 0≤C := (rpow_nonneg (degreePower_nonneg G p) (1/p)).trans hG
  have u1 : 0≤u-1 := by dsimp [u]; linarith [div_nonneg c0 (rpow_pos_of_pos npos (1/p)).le]
  have upos : 0<u := by linarith
  have pwr : n * (u-1)^p = C^p := by
    have id : u-1=C/n^(1/p) := by dsimp [u]; ring
    rw [id,Real.div_rpow c0 (rpow_pos_of_pos npos _).le,←rpow_mul npos.le]
    simp [pp.ne',npos.ne',mul_div_cancel₀]
  have su : s≤u := by
    by_contra! lt
    have strict := rpow_lt_rpow u1 (sub_lt_sub_right lt 1) pp
    exact (mul_lt_mul_of_pos_left strict npos).not_ge (budget.trans_eq pwr.symm)
  have eu := peak.interior.trans_le su
  have kpos := realChoose_positive eu
  by_contra! many
  have cp : 0<(G.cliqueFinset t).card := by
    exact_mod_cast ((mul_nonneg (div_pos npos upos).le kpos.le).trans_lt many)
  have uniform := Ordered.clique_uniform (t:=t) G
  let ne := Ordered.inhabited (card_pos.mp cp) uniform
  let x := Ordered.profile ne
  have product := Ordered.profile_product ne uniform
  have eq : (t.factorial:ℝ)*(n/u*realChoose u t)=n*falling (u-1) (t-1) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
    change ((k+1).factorial:ℝ)*(n/u*realChoose u (k+1))=n*falling (u-1) k
    rw [realChoose,falling_first]
    field_simp [upos.ne']
  have counts : n*falling (u-1) (t-1)<profileBlock x 0 t := by
    rw [←eq,product]
    exact mul_lt_mul_of_pos_left many (Nat.cast_pos.mpr (Nat.factorial_pos t))
  have strict := claim3 ht peak su x (fun i _ => Ordered.profile_one_le ne i)
    (Ordered.profile_step ne) (Ordered.profile_first_le ne (by omega)) counts
  have cap := (Ordered.graph_profile_power G ne (by omega) p pp).trans (degreePower_le_of_norm G pp hG)
  exact strict.not_ge (cap.trans_eq pwr.symm)

end
end CliquePowers
