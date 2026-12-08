import TightJoints.Structural.LineSizes
import TightJoints.Structural.ApexVolume
import TightJoints.RecordedTests

namespace TightJoints.Structural
open KKEntropy.Joints Kakeya MvPolynomial Finset MeasureTheory Metric Filter
open scoped Topology Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Fintype L] {d : ℕ}
    {C : Configuration K P L d}

theorem Tight.unit_beta {M : ℝ} (tight : Tight C M) (hd : 0<d) (p : P) :
    C.beta (fun _ => 1) p=fun _ => (M-d+1)⁻¹ := by
  funext i
  let l := C.pick p i
  have live := (C.linePoints_nonempty_iff l).mpr (tight.used hd ▸ mem_univ _)
  have size := tight.line_size hd l
  have nz : M-d+1≠0 := by linarith [tight.range]
  change 1-(C.lineWeight l:ℝ)*1/(∑ _∈C.linePoints l,(1:ℝ))=_
  rw [Configuration.lineWeight,Nat.cast_sub (by simpa using live.card_pos)]
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_one,size]
  field_simp
  ring

/-- Simultaneous priority tests with the apex truncated at just one joint. -/
def partialJets (n : ℕ) (p : P) (k : ℕ) (q : P) : Finset (Exponent d) :=
  (C.tests n (fun _ => 1) q).filter fun a => q≠p ∨ a.degree<k

private theorem degree_count_lower {n : ℕ} (hn : 0<n) (d : ℕ) :
    1/(d.factorial:ℝ) ≤ ((n+d).choose d:ℝ)*(1/(n:ℝ))^d := by
  have nat : n^d ≤ d.factorial*(n+d).choose d := calc
    _ ≤ (n+1)^d := Nat.pow_le_pow_left (Nat.le_succ _) _
    _ ≤ (n+1).ascFactorial d := Nat.pow_succ_le_ascFactorial _ _
    _ = _ := Nat.ascFactorial_eq_factorial_mul_choose _ _
  rw [one_div_pow,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  simpa only [one_mul,mul_one,mul_comm] using
    (show (n:ℝ)^d≤(d.factorial:ℝ)*((n+d).choose d:ℝ) by exact_mod_cast nat)

/-- The strict cap loss leaves fewer homogeneous linear conditions than
the dimension of polynomials of degree at most n. -/
theorem partialJets_fewer {M ε : ℝ} (tight : Tight C M) (hd : 0<d) (eps : 0<ε)
    (small : ε<1) (p : P) : ∀ᶠ n : ℕ in atTop,
      (∑q,(partialJets (C:=C) n p ⌈((1-ε)*d/M)*n⌉₊ q).card)<(n+d).choose d := by
  let r := (1-ε)*d/M
  let β := fun _ : Fin d => (M-d+1)⁻¹
  let R (q : P) := if q=p then r else 1
  let E (q : P) := S β (R q)
  have cap : polyVolume β r < polyVolume β 1 := apex_volume_gap hd tight.range eps small
  have jp : (Fintype.card P:ℝ)≠0 := Nat.cast_ne_zero.mpr tight.points_pos.ne'
  have sum_lt : (∑q,volume.real (E q))<1/(d.factorial:ℝ) := calc
    _ < ∑ _ : P,polyVolume β 1 := by
      apply sum_lt_sum _ ⟨p,mem_univ _,?_⟩
      · intro q _
        by_cases h : q=p
        · simpa only [E,R,if_pos h,polyVolume] using cap.le
        · simp only [E,R,if_neg h,polyVolume,le_refl]
      · simpa [E,R,polyVolume] using cap
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,tight_uniform_volume tight]
      field_simp
  have lim : Tendsto (fun n : ℕ => ∑ q,volume.real (cthickening (1/(n:ℝ)) (E q)))
      atTop (𝓝 (∑q,volume.real (E q))) :=
    tendsto_finsetSum _ fun q _ => tendsto_grid_volume (isCompact_S ..)
  filter_upwards [lim.eventually_lt_const sum_lt,eventually_gt_atTop (0:ℕ)] with n bound hn
  let k := ⌈r*n⌉₊
  have norm (q : P) {a : Exponent d} (ha : a∈partialJets (C:=C) n p k q) :
      (fun i => (a i:ℝ)/n)∈E q := by
    obtain ⟨h,cut⟩ := mem_filter.mp ha
    have full := C.normalized_mem hn (fun _ => 1) (fun _ => one_pos) q h
    rw [tight.unit_beta hd q] at full
    by_cases hq : q=p
    · simp only [E,R,if_pos hq]
      refine ⟨full.1,?_,full.2.2⟩
      have lt := Nat.lt_ceil.mp (cut.resolve_left (not_not.mpr hq))
      rw [←sum_div,←Nat.cast_sum,←Finsupp.degree_eq_sum,div_le_iff₀ (Nat.cast_pos.mpr hn)]
      exact lt.le
    · simpa only [E,R,if_neg hq,β] using full
  have sc : (∑q,((partialJets (C:=C) n p k q).card:ℝ))*(1/(n:ℝ))^d <
      ((n+d).choose d:ℝ)*(1/(n:ℝ))^d := calc
    _ = ∑q,((partialJets (C:=C) n p k q).card:ℝ)*(1/(n:ℝ))^d := sum_mul ..
    _ ≤ _ := sum_le_sum fun q _ => count_grid_le hn _ (isCompact_S ..) (fun _ ha => norm q ha)
    _ < 1/(d.factorial:ℝ) := bound
    _ ≤ _ := degree_count_lower hn d
  exact_mod_cast (lt_of_mul_lt_mul_right sc (by positivity : 0≤(1/(n:ℝ))^d))

omit [Fintype L] in
private theorem polynomial_of_fewer (n : ℕ) (A : P→Finset (Exponent d))
    (few : (∑ q,(A q).card)<(n+d).choose d) :
    ∃ f : Poly (Fin d) K, f≠0 ∧ f.totalDegree≤n ∧ ∀q,∀a∈A q,C.jet q a f=0 := by
  let S := boundedExponents d n
  let V := restrictSupport K (S : Set (Exponent d))
  let values : V →ₗ[K] (q : P) → ↥(A q) → K :=
    LinearMap.pi fun q => LinearMap.pi fun a => (C.jet q a.val).comp V.subtype
  have ni : ¬ Function.Injective values := by
    intro inj
    have le := LinearMap.finrank_le_finrank_of_injective inj
    have dim : Module.finrank K V = S.card :=
      (Module.finrank_eq_card_basis (basisRestrictSupport K (S : Set (Exponent d)))).trans
        ((Fintype.card_congr (Equiv.refl ↥S)).trans (Fintype.card_coe _))
    rw [dim,Module.finrank_pi_fintype] at le
    exact (not_le_of_gt few) (by simpa only [S,card_boundedExponents,
      Module.finrank_fintype_fun_eq_card,Fintype.card_coe] using le)
  rw [injective_iff_map_eq_zero] at ni
  push Not at ni
  obtain ⟨f,hf,nz⟩ := ni
  refine ⟨f.val,fun h => nz (Subtype.ext h),Finset.sup_le ?_,fun q a ha => ?_⟩
  · intro a ha
    have sub : (f.val.support : Set (Exponent d)) ⊆ (S : Set (Exponent d)) := f.property
    exact mem_boundedExponents.mp (sub ha)
  · exact congrFun (congrFun hf q) ⟨a,ha⟩

theorem exists_partial_polynomial {M ε : ℝ} (tight : Tight C M) (hd : 0<d) (eps : 0<ε)
    (small : ε<1) (p : P) : ∀ᶠ n : ℕ in atTop, ∃ f : Poly (Fin d) K,
      f≠0 ∧ f.totalDegree≤n ∧ ∀q,∀a∈partialJets (C:=C) n p ⌈((1-ε)*d/M)*n⌉₊ q,C.jet q a f=0 := by
  filter_upwards [partialJets_fewer tight hd eps small p] with n h
  exact polynomial_of_fewer n _ h

end
end TightJoints.Structural
