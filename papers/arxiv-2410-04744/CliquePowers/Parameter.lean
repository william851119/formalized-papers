import CliquePowers.LinkScalar

namespace CliquePowers
open Finset Set Real
noncomputable section

private theorem factor_positive {x : ℝ} {k i : ℕ} (hx : (k:ℝ)-1<x) (hi : i∈range k) :
    0<x-i := by
  have bound : (i:ℝ)+1≤k := by exact_mod_cast mem_range.mp hi
  linarith

theorem realChoose_positive {k : ℕ} {x : ℝ} (hx : (k:ℝ)-1<x) :
    0<realChoose x k :=
  div_pos (prod_pos (fun _ h => factor_positive hx h)) (Nat.cast_pos.mpr (Nat.factorial_pos _))

theorem realChoose_strictMono (k : ℕ) (hk : 0<k) :
    StrictMonoOn (fun x : ℝ => realChoose x k) (Ioi ((k:ℝ)-1)) := by
  intro x hx y _ lt
  exact div_lt_div_of_pos_right
    (prod_lt_prod_of_nonempty (fun _ h => factor_positive hx h)
      (fun i _ => sub_lt_sub_right lt (i:ℝ)) (nonempty_range_iff.mpr hk.ne'))
    (Nat.cast_pos.mpr (Nat.factorial_pos _))

private theorem one_le_choose {x : ℝ} {k : ℕ} (hk : 0<k) (hx : (k:ℝ)≤x) :
    1≤realChoose x k := by
  have le := (realChoose_strictMono k hk).monotoneOn
    (show (k:ℝ)∈Ioi ((k:ℝ)-1) by change (k:ℝ)-1<k; linarith)
    (show x∈Ioi ((k:ℝ)-1) by change (k:ℝ)-1<x; linarith) hx
  simpa using le

/-- The interpolation budget of Theorem 10(i) on its increasing branch. -/
def hyperBudget (r j : ℕ) (p x : ℝ) := (realChoose x j)^(1/p)*realChoose (x-j) (r-j)

theorem hyperBudget_mono {r j : ℕ} (hj : 0<j) (hjr : j<r) {p : ℝ} (hp : 0<p) :
    StrictMonoOn (hyperBudget r j p) (Ioi ((r:ℝ)-1)) := by
  intro x hx y hy lt
  change (r:ℝ)-1<x at hx
  change (r:ℝ)-1<y at hy
  have cast : ((r-j : ℕ):ℝ)=(r:ℝ)-j := Nat.cast_sub hjr.le
  have jr : (j:ℝ)<r := by exact_mod_cast hjr
  have xj : (j:ℝ)-1<x := by linarith
  have xu : ((r-j:ℕ):ℝ)-1<x-j := by rw [cast]; linarith
  have left := (realChoose_strictMono j hj).monotoneOn xj (xj.trans lt) lt.le
  have right := realChoose_strictMono (r-j) (Nat.sub_pos_of_lt hjr) xu
    (xu.trans (sub_lt_sub_right lt (j:ℝ))) (sub_lt_sub_right lt (j:ℝ))
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (rpow_le_rpow (realChoose_positive xj).le left (one_div_pos.mpr hp).le)
    right (realChoose_positive xu).le (rpow_pos_of_pos (realChoose_positive (xj.trans lt)) _)

theorem hyperParameter_unique {r j : ℕ} (hj : 0<j) (hjr : j<r) {p C : ℝ}
    (hp : 0<p) (hC : 0<C) :
    ∃! u : ℝ, (r:ℝ)-1<u ∧ C=(realChoose u j)^(1/p)*realChoose (u-j) (r-j) := by
  let q := r-j
  have hq : 0<q := Nat.sub_pos_of_lt hjr
  have cq : (q:ℝ)=(r:ℝ)-j := Nat.cast_sub hjr.le
  have left : hyperBudget r j p (r-1) = 0 := by
    have e : (r:ℝ)-1-j = (q-1:ℕ) := by rw [Nat.cast_sub (by omega : 1≤q),cq]; push_cast; ring
    simp [hyperBudget,e,realChoose_natCast,Nat.choose_eq_zero_of_lt (by omega : q-1<r-j)]
  obtain ⟨N,hN⟩ := exists_nat_ge (max 1 C)
  have npos : 1≤N := by exact_mod_cast (le_max_left (1:ℝ) C).trans hN
  obtain ⟨a,ha,e⟩ := link_interpolation hq le_rfl (by simpa using npos)
  let b : ℝ := a+j
  have jb : (j:ℝ)≤b := by dsimp [b]; linarith [Nat.cast_nonneg (α:=ℝ) q]
  have rb : (r:ℝ)-1 ≤ b := by dsimp [b]; linarith
  have big : C ≤ hyperBudget r j p b := by
    have eq : b-j = a := by dsimp [b]; ring
    unfold hyperBudget; rw [eq,show realChoose a (r-j)=N from e]
    exact ((le_max_right _ _).trans hN).trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (one_le_rpow (one_le_choose hj jb) (one_div_pos.mpr hp).le))
  have cont : Continuous (hyperBudget r j p) := by
    unfold hyperBudget realChoose falling
    fun_prop (disch := first | left; positivity | right; positivity | positivity)
  obtain ⟨u,hu,e⟩ := intermediate_value_Icc rb cont.continuousOn
    (show C ∈ Set.Icc (hyperBudget r j p (r-1)) (hyperBudget r j p b) from
      ⟨by simpa only [left] using hC.le,big⟩)
  have gu : (r:ℝ)-1<u := lt_of_le_of_ne hu.1 (fun eq => by rw [←eq,left] at e; linarith)
  refine ⟨u,⟨gu,e.symm⟩,?_⟩
  rintro v ⟨gv,ev⟩
  exact (hyperBudget_mono hj hjr hp).injOn gv gu (ev.symm.trans e.symm)

theorem graphParameter_gt_one {u p C : ℝ} (hu : 0<u) (hC : 0<C)
    (h : C=u^(1/p)*(u-1)) : 1<u := by
  have pos := (mul_pos_iff_of_pos_left (rpow_pos_of_pos hu (1/p))).mp (h ▸ hC)
  linarith

theorem graphParameter_unique {p C : ℝ} (hp : 0<p) (hC : 0<C) :
    ∃! u : ℝ, 0<u ∧ C=u^(1/p)*(u-1) := by
  obtain ⟨u,⟨gu,e⟩,unique⟩ := hyperParameter_unique (r:=2) (j:=1) (by decide) (by decide) hp hC
  have one (z : ℝ) : realChoose z 1=z := by simp [realChoose,falling]
  norm_num [one] at gu e unique
  refine ⟨u,⟨by linarith,by simpa only [one_div] using e⟩,?_⟩
  rintro v ⟨pos,eq⟩
  exact unique v (graphParameter_gt_one pos hC eq) (by simpa only [one_div] using eq)

/-- The equation of Theorem 10(i), without its intended branch restriction,
can have more than one positive root. -/
theorem positive_hyper_parameter_not_unique :
    ¬∃! u : ℝ, 0<u ∧ (3/16:ℝ)=(realChoose u 1)^(1/(1:ℝ))*realChoose (u-1) (3-1) := by
  obtain ⟨v,⟨gt,eq⟩,_⟩ := hyperParameter_unique (r:=3) (j:=1) (p:=1) (C:=3/16)
    (by decide) (by decide) (by norm_num) (by norm_num)
  have small : (3/16:ℝ)=(realChoose (1/2) 1)^(1/(1:ℝ))*realChoose (1/2-1) (3-1) := by
    norm_num [realChoose,falling,prod_range_succ,Nat.factorial]
  rintro ⟨u,_,uniq⟩
  have e : v=1/2 := (uniq v ⟨by norm_num at gt; linarith,by simpa only [Nat.cast_one] using eq⟩).trans
    (uniq _ ⟨by norm_num,small⟩).symm
  norm_num at gt
  linarith

/-- A reading of the parameter in Theorem 10(i) as unique among all positive reals. -/
def PositiveHyperParameterUnique : Prop :=
  ∀ {t r j : ℕ}, 0<j → j<r → r<t → ∀ p C : ℝ, 0<p → p≤((t-j:ℕ):ℝ)/(r-j:ℕ) → 0<C →
    ∃! u : ℝ, 0<u ∧ C=(realChoose u j)^(1/p)*realChoose (u-j) (r-j)

theorem not_positiveHyperParameterUnique : ¬PositiveHyperParameterUnique := by
  intro h
  apply positive_hyper_parameter_not_unique
  simpa only [Nat.cast_one] using h (t:=4) (r:=3) (j:=1) (by decide) (by decide)
    (by decide) 1 (3/16) (by norm_num) (by norm_num) (by norm_num)

end
end CliquePowers
