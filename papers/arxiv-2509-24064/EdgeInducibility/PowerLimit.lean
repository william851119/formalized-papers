import EdgeInducibility.DensityScale

namespace EdgeInducibility
open Filter Real
open scoped Topology
noncomputable section

/-- For a fixed ordered host, lower powers of the blowup parameter contribute
o(t^d) edges. This remains valid when some cross edges are absent. -/
theorem edgeCount_power_limit {n d c : ℕ} (hd : 0<d) (m : ℕ→ℕ)
    (bounds : ∀t,1≤t→n*t^d≤m t ∧ m t≤n*t^d+c*t^(d-1)) :
    Tendsto (fun t:ℕ=>(m t:ℝ)/(t:ℝ)^d) atTop (𝓝 (n:ℝ)) := by
  have lim : Tendsto (fun t:ℕ=>(n:ℝ)+(c:ℝ)*(t:ℝ)⁻¹) atTop (𝓝 (n:ℝ)) := by
    simpa using (tendsto_const_nhds (x:=(n:ℝ))).add ((tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (c:ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with t ht
    exact (le_div_iff₀ (by positivity : 0<(t:ℝ)^d)).mpr (by exact_mod_cast (bounds t ht).1)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with t ht
    have tp : (t:ℝ)≠0 := by positivity
    apply (div_le_iff₀ (by positivity : 0<(t:ℝ)^d)).mpr
    have high : (m t:ℝ)≤(n:ℝ)*(t:ℝ)^d+(c:ℝ)*(t:ℝ)^(d-1) := by exact_mod_cast (bounds t ht).2
    refine high.trans_eq ?_
    rw [add_mul]
    congr 1
    nth_rw 2 [show d=(d-1)+1 by omega]
    rw [pow_succ]
    field_simp

/-- A sequence of increasingly large blowups gives a lower bound on the
limsup over every edge count. -/
theorem powers_give_limsup {n k d c a : ℕ} (hn : 0<n) (hd : 0<d) (m f : ℕ→ℕ)
    (bounds : ∀t,1≤t→n*t^d≤m t ∧ m t≤n*t^d+c*t^(d-1))
    (copies : ∀t,a*(t^d)^k≤f (m t))
    (bound : IsBoundedUnder (·≤·) atTop (fun l:ℕ=>(f l:ℝ)/(l:ℝ)^k)) :
    (a:ℝ)/(n:ℝ)^k≤limsup (fun l:ℕ=>(f l:ℝ)/(l:ℝ)^k) atTop := by
  let g (l : ℕ) := (f l:ℝ)/(l:ℝ)^k
  have growth : Tendsto m atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (tendsto_id (α:=ℕ))
    filter_upwards [eventually_ge_atTop (1:ℕ)] with t ht
    exact (Nat.le_pow hd).trans ((Nat.le_mul_of_pos_left _ hn).trans (bounds t ht).1)
  have co : (map m atTop).IsCoboundedUnder (·≤·) g :=
    isCoboundedUnder_le_of_eventually_le _ (Eventually.of_forall (fun t=>show 0≤g t by dsimp [g]; positivity))
  have cb : atTop.IsBoundedUnder (·≤·) (g∘m) := by
    obtain ⟨B,upper⟩ := bound
    exact ⟨B,growth.eventually (show ∀ᶠ t:ℕ in atTop,g t≤B from upper)⟩
  refine le_trans ?_ (growth.limsup_comp_le_limsup co bound)
  let h (t : ℕ) := (a:ℝ)/((m t:ℝ)/(t:ℝ)^d)^k
  have limit : Tendsto h atTop (𝓝 ((a:ℝ)/(n:ℝ)^k)) :=
    tendsto_const_nhds.div ((edgeCount_power_limit hd m bounds).pow k) (by positivity)
  rw [←limit.limsup_eq]
  apply limsup_le_limsup _
    (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall (fun t=>show 0≤h t by dsimp [h]; positivity)))
    cb
  filter_upwards [eventually_ge_atTop (1:ℕ)] with t ht
  have tp : (t:ℝ)≠0 := by positivity
  have mp : 0<(m t:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0<n*t^d) (bounds t ht).1)
  change (a:ℝ)/((m t:ℝ)/(t:ℝ)^d)^k≤(f (m t):ℝ)/(m t:ℝ)^k
  have cp : (a:ℝ)*((t:ℝ)^d)^k≤f (m t) := by exact_mod_cast copies t
  rw [div_pow,div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right cp (by positivity)

end
end EdgeInducibility
