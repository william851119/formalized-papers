import EdgeInducibility.LocalPathCounting
import EdgeInducibility.Sandwich

namespace EdgeInducibility.LocalGraph.PathHost
open Filter Finset
open scoped Topology Classical
noncomputable section

def baseCount (k : ℕ) := 2*(k.choose 3+k.choose 2*k+k^3)

theorem host_recurrence (k : ℕ) :
    baseCount k+2*pathThree.extremum k true ≤ pathThree.extremum (4*k) true := by
  obtain ⟨H,h,eq⟩ := pathThree.extremum_attained k true
  obtain ⟨σ,dag⟩ := enlarge_acyclic (h rfl)
  have step := (four_class_count H σ).trans (pathThree.count_le_extremum_card true _ (fun _=>dag))
  rw [eq] at step
  have size : Fintype.card (Host k)=4*k := by
    simp only [Host,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    omega
  simpa only [size,baseCount] using step

private theorem base_limit :
    Tendsto (fun k : ℕ=>(baseCount k:ℝ)/(k:ℝ)^3) atTop (𝓝 (10/3)) := by
  have b3 := choose_ratio_limit 3
  have b2 := choose_ratio_limit 2
  have one : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have lim := ((b3.add b2).add one).const_mul 2
  norm_num [Nat.factorial] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have ne : (n:ℝ)≠0 := by positivity
  simp only [baseCount,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

/-- The geometric series in the four-class construction, with the two
recursively inserted path counts included. -/
theorem path_inducibility_lower : 10/31≤pathThree.inducibility true := by
  let f (k : ℕ) := pathThree.extremum k true
  let u (k : ℕ) := (f k:ℝ)/(k:ℝ)^3
  let U := limsup u atTop
  have nn (k) : 0≤u k := by dsimp only [u]; positivity
  have ub : IsBoundedUnder (·≤·) atTop u := normalized_bound f 3 (fun n=>by simpa [f] using pathThree.extremum_le_choose n true)
  obtain ⟨a,ha,grows⟩ := exists_seq_tendsto_limsup (isCoboundedUnder_le_of_eventually_le atTop
    (Eventually.of_forall nn)) ub
  let b (i : ℕ) := 4*a i
  have grow : Tendsto b atTop atTop := tendsto_atTop_mono (fun i=>Nat.le_mul_of_pos_left _ (by decide : 0<4)) grows
  let lower (i : ℕ) := ((baseCount (a i):ℝ)/(a i:ℝ)^3+2*u (a i))/64
  have lim : Tendsto lower atTop (𝓝 ((10/3+2*U)/64)) :=
    ((base_limit.comp grows).add (ha.const_mul 2)).div_const _
  have le : lower≤ᶠ[atTop] u∘b := by
    filter_upwards [grows.eventually_ge_atTop 1] with i hi
    have step : (baseCount (a i):ℝ)+2*f (a i) ≤ f (4*a i) := by exact_mod_cast host_recurrence (a i)
    have ne : (a i:ℝ)≠0 := by positivity
    change ((baseCount (a i):ℝ)/(a i:ℝ)^3+2*((f (a i):ℝ)/(a i:ℝ)^3))/64 ≤
      (f (4*a i):ℝ)/((4*a i:ℕ):ℝ)^3
    push_cast
    field_simp
    nlinarith
  have sub : IsBoundedUnder (·≤·) atTop (u∘b) := by
    obtain ⟨c,hc⟩ := ub
    exact ⟨c,grow.eventually (show ∀ᶠ i in atTop,u i≤c from hc)⟩
  have low (i) : 0≤lower i := by dsimp only [lower]; positivity [nn (a i)]
  have comp := grow.limsup_comp_le_limsup (u:=u) (isCoboundedUnder_le_of_eventually_le _ (Eventually.of_forall nn)) ub
  have h := (limsup_le_limsup le (isCoboundedUnder_le_of_eventually_le _ (Eventually.of_forall low)) sub).trans comp
  rw [lim.limsup_eq] at h
  change (10/3+2*U)/64≤U at h
  have normalize : U=pathThree.inducibility true/6 := by
    simpa [U,u,f,inducibility,Nat.factorial] using limsup_choose_normalization 3 f (fun n=>by simpa [f] using pathThree.extremum_le_choose n true)
  rw [normalize] at h
  linarith
end
end EdgeInducibility.LocalGraph.PathHost
