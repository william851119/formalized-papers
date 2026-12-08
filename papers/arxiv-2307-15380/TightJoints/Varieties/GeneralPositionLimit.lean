import TightJoints.Varieties.GeneralPositionChoices

namespace TightJoints.Multiplicity.GeneralPosition
open SetTheory Finset Filter Real
open scoped Classical Topology
noncomputable section
variable {r : ℕ} (m : Fin r→ℕ)

private def factor (N : ℕ) (i : Fin r) : ℝ :=
  ((m i*N).choose (m i):ℝ)*(m i).factorial/((m i:ℝ)*N)^(m i)

private theorem factor_limit (mp : ∀i,0<m i) (i : Fin r) :
    Tendsto (fun N=>factor m N i) atTop (𝓝 1) := by
  let a := m i
  have pos := mp i
  have lim : Tendsto (fun M : ℕ=>(M.choose a:ℝ)/(M:ℝ)^a) atTop (𝓝 (1/(a.factorial:ℝ))) := by
    simpa only [Function.comp_def,CliquePowers.realChoose_natCast] using
      (KKEntropy.Questions.sharp_coefficient a).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have mulN : Tendsto (fun N : ℕ=>a*N) atTop atTop :=
    tendsto_atTop_mono (fun N=>Nat.le_mul_of_pos_left N pos) tendsto_id
  have b := (lim.comp mulN).mul_const (a.factorial:ℝ)
  rw [one_div,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))] at b
  apply b.congr
  intro N
  simp only [factor,a,Function.comp_apply,Nat.cast_mul]
  ring

/-- The s-th power of the ratio between the counting lower bound for ν*
and the entropy upper bound N in a general-position family. -/
def normalizedCount (N : ℕ) :=
  ((choices m N).card:ℝ)*(∏i,((m i).factorial:ℝ)/(m i:ℝ)^(m i))/(N:ℝ)^(order m)

theorem normalizedCount_tendsto (mp : ∀i,0<m i) :
    Tendsto (normalizedCount m) atTop (𝓝 1) := by
  have lim := tendsto_finsetProd univ (fun i _ => factor_limit m mp i)
  simp only [prod_const_one] at lim
  apply lim.congr
  intro N
  simp only [factor,normalizedCount,choices_card,Nat.cast_prod,prod_div_distrib,
    prod_mul_distrib,mul_pow,prod_pow_eq_pow_sum,order]
  ring

def localRatio (N : ℕ) : ℝ :=
  if h : 0<N then
    ((choices m N).card:ℝ)*(∏i,((m i).factorial:ℝ)/(m i:ℝ)^(m i))/
      (@entropyMultiplicity _ _ (choices m N) (choices_live m N h) (order m))^(order m)
  else 0

/-- Proposition 6.5 is sharp in the limit when all color classes grow
in general position. This compares the actual entropy multiplicity with
the actual number of unordered choices. -/
theorem general_position_sharp (sp : 0<order m) (mp : ∀i,0<m i) :
    Tendsto (localRatio m) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (normalizedCount_tendsto m mp) tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N pos
    rw [localRatio,dif_pos pos,normalizedCount]
    have ep : 0<@entropyMultiplicity _ _ (choices m N) (choices_live m N pos) (order m) := exp_pos _
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos ep _)
      (pow_le_pow_left₀ ep.le (entropy_cap m N pos sp) _)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N pos
    rw [localRatio,dif_pos pos]
    letI := choices_live m N pos
    let G := choices m N
    have ep : 0<entropyMultiplicity G (order m) := exp_pos _
    have bound := count_le_entropyMultiplicity G Sigma.fst m (order m) sp mp (fun e i => by
      have count := (mem_choices ..).mp e.prop i
      convert count using 2
      ext l
      simp [block])
    let A := (G.card:ℝ)*(∏i,((m i).factorial:ℝ)/(m i:ℝ)^(m i))
    have nn : 0≤A := by dsimp [A]; positivity
    have h := pow_le_pow_left₀ (rpow_nonneg nn _) bound (order m)
    rw [Real.rpow_inv_natCast_pow nn sp.ne'] at h
    exact (div_le_one (pow_pos ep _)).mpr h

/-- With one variety chosen from each color the counting comparison is
already exact at each positive finite class size in general position. -/
theorem general_position_exact (one : ∀i,m i=1) (sp : 0<order m) {N : ℕ} (pos : 0<N) :
    @entropyMultiplicity _ _ (choices m N) (choices_live m N pos) (order m)=(N:ℝ) := by
  letI := choices_live m N pos
  apply le_antisymm (entropy_cap m N pos sp)
  have bound := count_le_entropyMultiplicity (choices m N) Sigma.fst m (order m) sp
    (fun i=>by simp [one]) (fun e i=>by
      have h := (mem_choices ..).mp e.prop i
      convert h using 2
      ext l
      simp [block])
  have eq : ((choices m N).card:ℝ)*(∏i,((m i).factorial:ℝ)/(m i:ℝ)^(m i))=(N:ℝ)^(order m) := by
    simp [choices_card,one,order]
  rw [eq,Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) sp.ne'] at bound
  exact bound

end
end TightJoints.Multiplicity.GeneralPosition
