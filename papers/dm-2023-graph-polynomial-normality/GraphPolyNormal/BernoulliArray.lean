import GraphPolyNormal.BernoulliFactor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace GraphPolyNormal
open Complex Finset Filter
open scoped Topology
noncomputable section

private theorem product_error {ι : Type*} (s : Finset ι) (a b : ι→ℂ)
    (ha : ∀i, ‖a i‖≤1) (hb : ∀i, ‖b i‖≤1) :
    ‖(∏i∈s,a i)-(∏i∈s,b i)‖ ≤ ∑i∈s, ‖a i-b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s off ih =>
    rw [prod_insert off,prod_insert off,sum_insert off]
    have bd : ‖∏j∈s,b j‖≤1 := by
      rw [Complex.norm_prod]
      exact prod_le_one (fun _ _=>norm_nonneg _) (fun j _=>hb j)
    calc
      _ = ‖(a i-b i)*(∏j∈s,b j)+a i*((∏j∈s,a j)-(∏j∈s,b j))‖ := by congr 1; ring
      _ ≤ _ := norm_add_le ..
      _ ≤ _ := by
        rw [Complex.norm_mul,Complex.norm_mul]
        exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) bd)
          ((mul_le_of_le_one_left (norm_nonneg _) (ha i)).trans ih)

private theorem gaussian_factor_error (b t : ℝ) (hb : 0≤b) (hb' : b≤1) (small : |t|≤1) :
    ‖bernoulliFactor b t - exp (((-(bernoulliVar b*t^2/2)) : ℝ):ℂ)‖ ≤
      2*bernoulliVar b*|t|^3 := by
  let u := bernoulliVar b*t^2/2
  have v0 : 0≤bernoulliVar b := mul_nonneg hb (by linarith)
  have v1 : bernoulliVar b≤1 := (mul_le_one₀ hb' (by linarith : 0≤1-b) (by linarith))
  have eq : |t|^2=t^2 := sq_abs t
  have sq : t^2≤1 := by nlinarith [abs_nonneg t]
  have u0 : 0≤u := by dsimp [u]; positivity
  have us : u≤1 := by dsimp [u]; nlinarith [mul_le_one₀ v1 (sq_nonneg t) sq]
  have bound : ‖exp ((-u:ℝ):ℂ)-(1-(u:ℂ))‖ ≤ u^2 := by
    have h := Complex.norm_exp_sub_one_sub_id_le (x:=((-u:ℝ):ℂ))
    rw [Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg u0] at h
    convert h us using 2
    push_cast
    ring
  have usq : u^2≤bernoulliVar b*|t|^3 := by
    have uv : u ≤ bernoulliVar b*|t|^2 := by dsimp [u]; rw [eq]; nlinarith [mul_nonneg v0 (sq_nonneg t)]
    have ut : u≤|t| := by
      dsimp [u]; rw [←eq]
      nlinarith [mul_le_of_le_one_left (sq_nonneg |t|) v1,
        mul_le_of_le_one_right (abs_nonneg t) small,abs_nonneg t]
    calc
      u^2 = u*u := by ring
      _ ≤ (bernoulliVar b*|t|^2)*|t| := mul_le_mul uv ut u0 (mul_nonneg v0 (sq_nonneg _))
      _ = _ := by ring
  have h := norm_sub_le_norm_sub_add_norm_sub (bernoulliFactor b t) (1-(u:ℂ)) (exp ((-u:ℝ):ℂ))
  rw [norm_sub_rev (1-(u:ℂ))] at h
  have first := bernoulli_taylor b t hb hb' small
  change ‖bernoulliFactor b t-(1-(u:ℂ))‖ ≤ _ at first
  exact h.trans (by linarith)

theorem bernoulli_array_error {ι : Type*} [Fintype ι] (b : ι→ℝ) (lo : ∀i,0≤b i)
    (hi : ∀i,b i≤1) (t : ℝ) (small : |t|≤1) :
    ‖(∏i,bernoulliFactor (b i) t) - exp (((-(∑i,bernoulliVar (b i))*t^2/2):ℝ):ℂ)‖ ≤
      2*(∑i,bernoulliVar (b i))*|t|^3 := by
  let g (i : ι) := exp (((-(bernoulliVar (b i)*t^2/2)):ℝ):ℂ)
  have ge (i : ι) : ‖g i‖≤1 := by
    rw [show g i = (Real.exp (-(bernoulliVar (b i)*t^2/2)) : ℂ) from (Complex.ofReal_exp _).symm]
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    have v : 0≤bernoulliVar (b i) := mul_nonneg (lo i) (sub_nonneg.mpr (hi i))
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg v (sq_nonneg t)) (by norm_num))
  have product : (∏i,g i)=exp (((-(∑i,bernoulliVar (b i))*t^2/2):ℝ):ℂ) := by
    unfold g
    rw [←Complex.exp_sum]
    congr 1
    push_cast
    simp only [div_eq_mul_inv,Finset.sum_neg_distrib,←Finset.sum_mul,neg_mul]
  rw [←product]
  apply (product_error univ _ g (fun i=>norm_bernoulliFactor (b i) t (lo i) (hi i)) ge).trans
  calc
    _ ≤ ∑i,2*bernoulliVar (b i)*|t|^3 :=
      sum_le_sum (fun i _=>gaussian_factor_error _ _ (lo i) (hi i) small)
    _ = _ := by rw [←sum_mul,←mul_sum]

/-- Diverging total variance gives the standard Gaussian characteristic
function for a triangular array of independent, non-identical Bernoulli bits. -/
theorem bernoulli_array_limit {d : ℕ→ℕ} (b : (n:ℕ)→Fin (d n)→ℝ)
    (lo : ∀n i,0≤b n i) (hi : ∀n i,b n i≤1)
    (grows : Tendsto (fun n=>∑i,bernoulliVar (b n i)) atTop atTop) (t : ℝ) :
    Tendsto (fun n=>∏i,bernoulliFactor (b n i) (t/Real.sqrt (∑j,bernoulliVar (b n j))))
      atTop (𝓝 (exp (((-t^2/2):ℝ):ℂ))) := by
  let V (n : ℕ) := ∑i,bernoulliVar (b n i)
  let σ (n : ℕ) := Real.sqrt (V n)
  have diverges : Tendsto σ atTop atTop := Real.tendsto_sqrt_atTop.comp grows
  have decay : Tendsto (fun n=>2*|t|^3/σ n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop diverges
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>dist_nonneg)) _ decay
  filter_upwards [diverges.eventually_ge_atTop (|t|+1)] with n large
  have sp : 0<σ n := by linarith [abs_nonneg t]
  have vpos : 0≤V n := sum_nonneg (fun i _=>mul_nonneg (lo n i) (sub_nonneg.mpr (hi n i)))
  have eq : (σ n)^2=V n := Real.sq_sqrt vpos
  have scale : |t/σ n|=|t|/σ n := by rw [abs_div,abs_of_pos sp]
  have small : |t/σ n|≤1 := by rw [scale,div_le_one sp]; linarith
  have h := bernoulli_array_error (b n) (lo n) (hi n) _ small
  change ‖_ - exp (((-(V n)*(t/σ n)^2/2):ℝ):ℂ)‖≤2*V n*|t/σ n|^3 at h
  have e : -(V n)*(t/σ n)^2/2= -t^2/2 := by rw [←eq]; field_simp
  rw [scale,e] at h
  rw [dist_eq_norm]
  apply h.trans_eq
  rw [←eq]
  field_simp

end
end GraphPolyNormal
