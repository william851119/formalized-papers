import EdgeInducibility.IteratedCopies
import EdgeInducibility.Sandwich
import EdgeInducibility.LocalUnique

namespace EdgeInducibility.LocalGraph
open Filter Real
open scoped Topology Classical
noncomputable section
variable {V : Type*} [Fintype V] (L : LocalGraph V)

theorem powerGap_pos {k : ℕ} (hk : 2≤k) : 0<(k:ℝ)^k-k := by
  have h : (k:ℝ)^2≤(k:ℝ)^k := pow_le_pow_right₀ (by exact_mod_cast (show 1≤k by omega)) hk
  have large : (2:ℝ)≤k := by exact_mod_cast hk
  nlinarith

/-- The recurrence from a template with m classes, q transverse copies and
m choices of a single inner class. -/
theorem _root_.EdgeInducibility.recurrence_density (k m q : ℕ) (f : ℕ→ℕ)
    (bound : ∀ n,f n≤n.choose k) (mp : 0<m) (gap : 0<(m:ℝ)^k-m)
    (recur : ∀ n,q*n^k+m*f n≤f (m*n)) :
    (q:ℝ)*k.factorial/((m:ℝ)^k-m)≤limsup (fun n:ℕ=>(f n:ℝ)/(n.choose k:ℝ)) atTop := by
  let u (n : ℕ) := (f n:ℝ)/(n:ℝ)^k
  let U := limsup u atTop
  have nn (n) : 0≤u n := by dsimp [u]; positivity
  have ub : IsBoundedUnder (·≤·) atTop u := normalized_bound f k bound
  obtain ⟨a,ha,grows⟩ := exists_seq_tendsto_limsup (isCoboundedUnder_le_of_eventually_le atTop
    (Eventually.of_forall nn)) ub
  let b (i : ℕ) := m*a i
  have growB : Tendsto b atTop atTop := tendsto_atTop_mono (fun i=>Nat.le_mul_of_pos_left _ mp) grows
  let lower (i : ℕ) := ((q:ℝ)+(m:ℝ)*u (a i))/(m:ℝ)^k
  have limit : Tendsto lower atTop (𝓝 (((q:ℝ)+(m:ℝ)*U)/(m:ℝ)^k)) :=
    (tendsto_const_nhds.add (ha.const_mul (m:ℝ))).div_const _
  have eventuallyBound : lower≤ᶠ[atTop] u∘b := by
    filter_upwards [grows.eventually_ge_atTop 1] with i hi
    have pos : 0<(a i:ℝ) := by exact_mod_cast hi
    have step : (q:ℝ)*(a i:ℝ)^k+(m:ℝ)*f (a i)≤f (m*a i) := by exact_mod_cast recur (a i)
    change ((q:ℝ)+(m:ℝ)*((f (a i):ℝ)/(a i:ℝ)^k))/(m:ℝ)^k≤(f (m*a i):ℝ)/((m*a i:ℕ):ℝ)^k
    rw [Nat.cast_mul,mul_pow]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right step (show 0≤(m:ℝ)^k by positivity)]
  have subBound : IsBoundedUnder (·≤·) atTop (u∘b) := by
    obtain ⟨x,upp⟩ := ub
    exact ⟨x,growB.eventually (show ∀ᶠ t:ℕ in atTop,u t≤x from upp)⟩
  have lowerNN (i) : 0≤lower i := by dsimp [lower]; positivity [nn (a i)]
  have comp := growB.limsup_comp_le_limsup (u:=u)
    (isCoboundedUnder_le_of_eventually_le _ (Eventually.of_forall nn)) ub
  have h := (limsup_le_limsup eventuallyBound
    (isCoboundedUnder_le_of_eventually_le _ (Eventually.of_forall lowerNN)) subBound).trans comp
  rw [limit.limsup_eq] at h
  have hp : 0<(m:ℝ)^k := by positivity
  have hU : (q:ℝ)≤((m:ℝ)^k-m)*U := by
    have a := (div_le_iff₀ hp).mp h
    change (q:ℝ)+(m:ℝ)*U≤U*(m:ℝ)^k at a
    linarith
  have norm : U=limsup (fun n:ℕ=>(f n:ℝ)/(n.choose k:ℝ)) atTop/k.factorial :=
    limsup_choose_normalization k f bound
  rw [norm] at hU
  have fac : 0<(k.factorial:ℝ) := by positivity
  apply (div_le_iff₀ gap).mpr
  have aux := mul_le_mul_of_nonneg_right hU fac.le
  field_simp at aux
  linarith

theorem template_density (mode : Bool) (m q : ℕ) (mp : 0<m)
    (gap : 0<(m:ℝ)^(Fintype.card V)-m)
    (recur : ∀n,q*n^Fintype.card V+m*L.extremum n mode≤L.extremum (m*n) mode) :
    (q:ℝ)*(Fintype.card V).factorial/((m:ℝ)^(Fintype.card V)-m)≤L.inducibility mode :=
  recurrence_density _ m q _ (fun n=>L.extremum_le_choose n mode) mp gap recur

/-- The iterated blowup lower bound for the acyclic local vertex density uses
both the transverse copies and the copies inside one cluster at every iteration. -/
theorem acyclic_iterated_bound (cyc : L.Acyclic) (hk : 2≤Fintype.card V) :
    ((Fintype.card V).factorial:ℝ)/((Fintype.card V:ℝ)^(Fintype.card V)-Fintype.card V) ≤
      L.inducibility true := by
  simpa using L.template_density true (Fintype.card V) 1 (by omega) (powerGap_pos hk)
    (fun n=>by simpa using L.iterated_recurrence cyc hk n)

/-- Theorem 1.5 for the positive denominator, in matching coordinates. -/
theorem theorem1_5 (simple : L.SignedSimple) (unique : L.VerticalUnique) (hk : 2≤Fintype.card V) :
    (aut L.matched:ℝ)/((2:ℝ)^Fintype.card V*((Fintype.card V:ℝ)^Fintype.card V-Fintype.card V))
      ≤edgeInducibility L.matched := by
  let k := Fintype.card V
  have low := (L.acyclic_iterated_bound (L.proposition4_9.mp unique) hk).trans (L.theorem4_12_lower simple)
  have gap : 0<(k:ℝ)^k-k := powerGap_pos hk
  have au : (0:ℝ)<aut L.matched := by exact_mod_cast aut_pos _
  have fc : 0<(k.factorial:ℝ) := by positivity
  change (k.factorial:ℝ)/((k:ℝ)^k-k)≤(2:ℝ)^k*k.factorial/aut L.matched*edgeInducibility L.matched at low
  change (aut L.matched:ℝ)/((2:ℝ)^k*((k:ℝ)^k-k))≤_
  field_simp at low ⊢
  nlinarith [low]

end
end EdgeInducibility.LocalGraph
