import EntropyTuran.Extremal.AsymptoticSampling
import EntropyTuran.Extremal.Supersaturation

namespace EntropyTuran.Extremal
open Finset Filter CliquePowers Spectral
open scoped Classical Topology
noncomputable section

private theorem average_error {X I : Type*} [Fintype X] [Nonempty X]
    (S : Finset I) (c : ℝ) (f : I → X → ℝ) :
    mean (fun x => c + ∑ i∈S,f i x) = c + ∑ i∈S, mean (f i) := by
  simp only [mean,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,add_div]
  rw [sum_comm]
  simp [sum_div,(Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card X:ℝ)≠0)]

private theorem sampled_upper (F : Family) {k m : ℕ} (uniform : ∀ q A, F q A → Uniform A k)
    (hm : 0<m) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ n in atTop, ∀ G : Finset (Finset (Fin n)), Uniform G k → Free F G →
      injectiveFraction k m * samplingDensity k G ≤ blowupSup F k + ε := by
  let bad := (allGraphs k m).filter (fun T => ¬HomFree F T)
  let δ := ε/(bad.card+1:ℝ)
  have dp : 0<δ := div_pos ep (by positivity)
  have simultaneous : ∀ᶠ n in atTop, ∀ T∈bad, ∀ G : Finset (Finset (Fin n)),
      Free F G → templateProb k T G ≤ δ :=
    (eventually_all_finset bad).mpr (fun T mem => bad_template_rare uniform
      (mem_allGraphs.mp (mem_filter.mp mem).1) (mem_filter.mp mem).2 dp)
  filter_upwards [eventually_ge_atTop (1:ℕ),simultaneous] with n hn small
  intro G hu free
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  haveI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let indicator (T : Finset (Finset (Fin m))) (x : Fin m → Fin n) : ℝ :=
    if pullback G k x=T then 1 else 0
  have point (x : Fin m → Fin n) : samplingDensity k (pullback G k x) ≤
      blowupSup F k + ∑ T∈bad,indicator T x := by
    let A := pullback G k x
    have au : Uniform A k := pullback_uniform G k x
    have pos (T) : 0 ≤ indicator T x := by dsimp [indicator]; split <;> norm_num
    by_cases good : HomFree F A
    · have low : samplingDensity k A ≤ radius A k 1 := by
        simpa [samplingDensity] using uniform_radius_lower au
      exact (low.trans (radius_le_blowupSup au good)).trans
        (le_add_of_nonneg_right (sum_nonneg (fun T _ => pos T)))
    · have mem : A ∈ bad := mem_filter.mpr ⟨mem_allGraphs.mpr au,good⟩
      have one := single_le_sum (fun T _ => pos T) mem
      rw [show indicator A x=1 from if_pos rfl] at one
      exact (samplingDensity_le_one au hm).trans (by linarith [blowupSup_nonneg F k])
  have bound := mean_mono point
  rw [expected_samplingDensity hn hu,average_error] at bound
  have sumBound := sum_le_sum (fun T ht => small T ht G free)
  change (∑ T∈bad,mean (indicator T)) ≤ _ at sumBound
  have mass : bad.card*δ ≤ ε := by
    have eq := (div_mul_cancel₀ ε (by positivity : (bad.card+1:ℝ)≠0))
    change δ*(bad.card+1) = ε at eq
    nlinarith
  simp only [sum_const,nsmul_eq_mul] at sumBound
  linarith

/-- For fixed sample size, take the largest forbidden-free host at each n.
The extremal number is zero also when the class of allowed hosts is empty. -/
private theorem extremal_sampled_upper (F : Family) {k m : ℕ} (uniform : ∀ q A, F q A → Uniform A k)
    (hm : 0<m) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ n in atTop, injectiveFraction k m * (injectiveFraction k n * extremalDensity F k n) ≤
      blowupSup F k + ε := by
  filter_upwards [sampled_upper F uniform hm ep,eventually_ge_atTop k] with n cap hn
  let S := (allGraphs k n).filter (Free F)
  rcases S.eq_empty_or_nonempty with empty | nonempty
  · have h : extremalNumber F k n=0 := by change S.sup card=0; rw [empty]; rfl
    simp [extremalDensity,h,add_nonneg (blowupSup_nonneg F k) ep.le]
  · obtain ⟨G,mem,count⟩ := exists_mem_eq_sup S nonempty card
    have h := cap G (mem_allGraphs.mp (mem_filter.mp mem).1) (mem_filter.mp mem).2
    have pos : (n.choose k:ℝ)≠0 := (Nat.cast_pos.mpr (Nat.choose_pos hn)).ne'
    have eq : injectiveFraction k n * extremalDensity F k n = samplingDensity k G := by
      change extremalNumber F k n = G.card at count
      rw [injectiveFraction,extremalDensity,samplingDensity,count]
      field_simp
    rwa [eq]

/-- The asymptotic upper bound in Theorem 1.5, together with its
random-blowup lower bound, gives convergence of the extremal densities. -/
theorem extremalDensity_tendsto (F : Family) (k : ℕ) (uniform : ∀ q A, F q A → Uniform A k) :
    Tendsto (extremalDensity F k) atTop (𝓝 (blowupSup F k)) := by
  apply tendsto_order.mpr
  constructor
  · intro a lt
    filter_upwards [eventually_ge_atTop k] with n hn
    exact lt.trans_le (blowupSup_le_extremal F hn)
  · intro b gt
    let ε := (b-blowupSup F k)/4
    have ep : 0<ε := by dsimp [ε]; linarith
    have close := (fraction_tends_to_one k).eventually_const_lt (show 1-ε<1 by linarith)
    obtain ⟨m,hm,near⟩ := ((eventually_ge_atTop (1:ℕ)).and close).exists
    filter_upwards [eventually_ge_atTop (1:ℕ),close,extremal_sampled_upper F uniform hm ep] with n hn sn cap
    let d := extremalDensity F k n
    have dp : 0≤d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have d1 : d≤1 := extremalDensity_le_one F k n
    have sn1 := fraction_le_one k n hn
    have sm1 := fraction_le_one k m hm
    have lossN := mul_le_mul_of_nonneg_left d1 (sub_nonneg.mpr sn1)
    have sd1 : injectiveFraction k n*d ≤ 1 := mul_le_one₀ sn1 dp d1
    have lossM := mul_le_mul_of_nonneg_left sd1 (sub_nonneg.mpr sm1)
    change injectiveFraction k m*(injectiveFraction k n*d) ≤ blowupSup F k+ε at cap
    change d<b
    have eq : 4*ε = b-blowupSup F k := by dsimp [ε]; ring
    nlinarith only [lossN,lossM,near,sn,cap,ep,eq]

end
end EntropyTuran.Extremal
