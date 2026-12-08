import EvenDegeneracy.Random.BadGap

namespace EvenDegeneracy.Random.Bipartite
open Finset Real Filter
open scoped Classical Topology
noncomputable section

def halfSide (n : ℕ) (a : Fin n) : ℕ := if a.val<n/2 then 0 else 1

theorem halfSide_sizes {n : ℕ} (large : 3≤n) (j : ℕ) :
    (n:ℝ)/3 ≤ ((univ.filter (fun a=>halfSide n a=j%2)).card:ℝ) := by
  let cut : Fin n := ⟨n/2,by omega⟩
  have lo : (univ.filter (fun a=>halfSide n a=0))=Iio cut := by
    ext a
    simp only [mem_filter,mem_univ,true_and,mem_Iio,halfSide]
    change (if a.val<n/2 then 0 else 1)=0 ↔ a.val<n/2
    split <;> simp_all
  have hi : (univ.filter (fun a=>halfSide n a=1))=Ici cut := by
    ext a
    simp only [mem_filter,mem_univ,true_and,mem_Ici,halfSide]
    change (if a.val<n/2 then 0 else 1)=1 ↔ n/2≤a.val
    split <;> omega
  have rem := Nat.mod_lt j (by decide : 0<2)
  rcases (by omega : j%2=0 ∨ j%2=1) with h|h
  · rw [h,lo,Fin.card_Iio]
    have h' : n≤3*(n/2) := by omega
    exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (show n≤cut.val*3 by simp [cut]; omega))
  · rw [h,hi,Fin.card_Ici]
    exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (show n≤(n-cut.val)*3 by simp [cut]; omega))

theorem scale_3_17 {s : ℝ} (sp : 0<s) (sh : s≤1/2) :
    ∀ᶠ η : ℕ in atTop, ∀ n m : ℕ,
      5*((m+1:ℕ):ℝ)≤(n:ℝ)*s → (n:ℝ)≤exp (η*s^2/10) → (η:ℝ)*s/10≤((m+1:ℕ):ℝ) →
      3≤n ∧ (n:ℝ)*exp (-2*((m+1-2:ℕ):ℝ)*s)≤1/4 ∧
      (n:ℝ)*exp (-2*(m+1)*s)+(2*(m+1)*exp (-(n:ℝ)*s/3))*(2:ℝ)^m≤exp (-(η:ℝ)*s^2/20) ∧
      exp (-(η:ℝ)*s^2/20)<1 := by
  have tend : Tendsto (fun η : ℕ=>(η:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [tend.eventually_ge_atTop (1440/s),tend.eventually_ge_atTop (80/s^2)] with η ηk ηs n m wide limit tall
  have ηs' : 80≤(η:ℝ)*s^2 := (div_le_iff₀ (sq_pos_of_pos sp)).mp ηs
  have ηk' : 1440≤(η:ℝ)*s := (div_le_iff₀ sp).mp ηk
  push_cast at wide tall
  let k : ℝ := m+1
  have kl : 144≤k := by dsimp [k]; linarith
  have kpos : 0≤k := by linarith
  have ns : 5*k≤n*s := wide
  have ts : η*s/10≤k := tall
  have npos : 0≤(n:ℝ) := by positivity
  have hn : 3≤n := by
    have : (3:ℝ)≤n := by nlinarith [mul_nonneg npos (sub_nonneg.mpr sh)]
    exact_mod_cast this
  have km : 2≤m+1 := by dsimp [k] at kl; exact_mod_cast (show (2:ℝ)≤(m:ℝ)+1 by linarith)
  have cast : ((m+1-2:ℕ):ℝ)=k-2 := by rw [Nat.cast_sub km]; push_cast; rfl
  have two : 2≤exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  have four : 4≤exp 2 := by
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith [sq_nonneg (exp 1-2)]
  have ts' := mul_le_mul_of_nonneg_right ts sp.le
  have coeff : (n:ℝ)*exp (-2*k*s)≤exp (-(η:ℝ)*s^2/10) :=
    (mul_le_mul_of_nonneg_right limit (exp_pos _).le).trans <| by rw [←exp_add]; apply exp_le_exp.mpr; nlinarith
  have mask : (n:ℝ)*exp (-2*(k-2)*s)≤exp (-2) :=
    (mul_le_mul_of_nonneg_right limit (exp_pos _).le).trans <| by rw [←exp_add]; apply exp_le_exp.mpr; nlinarith
  have power : (2:ℝ)^(m+1)≤exp k := by
    calc
      _ ≤ (exp 1)^(m+1) := pow_le_pow_left₀ (by norm_num) two _
      _ = _ := by rw [←exp_nat_mul]; simp [k]
  have linear : k≤exp (k/6) := by
    have h := add_one_le_exp (k/12)
    have pos : 0≤k/12+1 := by linarith
    have sq := mul_self_le_mul_self pos h
    rw [←exp_add,show k/12+k/12=k/6 by ring] at sq
    nlinarith [mul_nonneg kpos (show 0≤k-144 by linarith)]
  have b : (2*k*exp (-(n:ℝ)*s/3))*(2:ℝ)^m ≤ exp (-(η:ℝ)*s^2/10) := by
    calc
      _ = (2:ℝ)^(m+1)*k*exp (-(n:ℝ)*s/3) := by rw [pow_succ]; ring
      _ ≤ exp k*exp (k/6)*exp (-(n:ℝ)*s/3) :=
        mul_le_mul_of_nonneg_right (mul_le_mul power linear kpos (exp_pos _).le) (exp_pos _).le
      _ ≤ _ := by
        rw [←exp_add,←exp_add]
        apply exp_le_exp.mpr
        nlinarith [mul_nonneg (show 0≤(η:ℝ)*s by positivity) (sub_nonneg.mpr sh)]
  refine ⟨hn,?_,?_,exp_lt_one_iff.mpr (by nlinarith)⟩
  · rw [cast]
    refine mask.trans ?_
    rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) four
  · apply (add_le_add coeff b).trans
    calc
      _ = 2*exp (-(η:ℝ)*s^2/10) := by ring
      _ ≤ exp ((η:ℝ)*s^2/20)*exp (-(η:ℝ)*s^2/10) := mul_le_mul_of_nonneg_right (two.trans (exp_le_exp.mpr (by linarith))) (exp_pos _).le
      _ = _ := by rw [←exp_add]; congr 1; ring

end
end EvenDegeneracy.Random.Bipartite
