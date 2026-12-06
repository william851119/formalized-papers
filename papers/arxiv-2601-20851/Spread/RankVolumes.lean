import Spread.LocalLimits
import Kakeya.SimplexVolume

namespace Spread
open MeasureTheory Set Kakeya
open scoped ENNReal
noncomputable section

/-- Horizontal simplex with a half-open vertical interval; the conventions give
an exact disjoint subdivision at a sloping face. -/
def band (s : ℕ) (u : ℝ) (l h : (Fin s → ℝ) → ℝ) : Set (ℝ × (Fin s → ℝ)) :=
  {z | z.2 ∈ positiveSimplex s u ∧ z.1 ∈ Ico (l z.2) (h z.2)}

private theorem measurable_band (s : ℕ) (u : ℝ) {l h : (Fin s → ℝ) → ℝ}
    (ml : Measurable l) (mh : Measurable h) : MeasurableSet (band s u l h) :=
  ((measurable_positiveSimplex s u).preimage measurable_snd).inter
    ((measurableSet_le (ml.comp measurable_snd) measurable_fst).inter
      (measurableSet_lt measurable_fst (mh.comp measurable_snd)))

private theorem volume_band (s : ℕ) (u : ℝ) {l h : (Fin s → ℝ) → ℝ}
    (ml : Measurable l) (mh : Measurable h) :
    volume (band s u l h) = ∫⁻ x in positiveSimplex s u, ENNReal.ofReal (h x-l x) := by
  change (volume.prod volume) _ = _
  rw [Measure.prod_apply_symm (measurable_band s u ml mh),
    ←lintegral_indicator (measurable_positiveSimplex s u)]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ positiveSimplex s u
  · have slice : (fun y => (y,x)) ⁻¹' band s u l h = Ico (l x) (h x) := by ext; simp [band,hx]
    rw [slice,Real.volume_Ico,indicator_of_mem hx]
  · have slice : (fun y => (y,x)) ⁻¹' band s u l h = ∅ := by ext; simp [band,hx]
    rw [slice,measure_empty,indicator_of_notMem hx]

private theorem simplexSlacks (s : ℕ) (u : ℝ) (hu : 0<u) :
    ∫⁻ x in positiveSimplex s u, ENNReal.ofReal (u-∑ i, x i) =
      ENNReal.ofReal (u^(s+1)/(s+1).factorial) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s+1) => ℝ) 0).symm
  have mp : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ : Fin (s+1) => ℝ) 0).symm _
  have eq : e ⁻¹' positiveSimplex (s+1) u =
      band s u (fun _ => 0) (fun x => u-∑ i, x i) := by
    ext ⟨y,x⟩
    have cons : e (y,x)=Fin.cons y x := Fin.insertNth_zero' y x
    simp only [mem_preimage,positiveSimplex,mem_setOf_eq,cons,Fin.forall_fin_succ,
      Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,band,mem_Ico]
    constructor
    · rintro ⟨⟨A,B⟩,C⟩
      exact ⟨⟨B,by linarith⟩,A,by linarith⟩
    · rintro ⟨⟨A,_⟩,B,C⟩
      exact ⟨⟨B,A⟩,by linarith⟩
  have v := volume_positiveSimplex (s+1) u hu
  rw [←mp.measure_preimage (measurable_positiveSimplex _ _).nullMeasurableSet,eq,
    volume_band _ _ (by fun_prop) (by fun_prop)] at v
  simpa using v

def testPolytope (s : ℕ) (u v : ℝ) :=
  band s u (fun _ => 0) (fun x => v-∑ i, x i)

theorem volume_testPolytope (s : ℕ) {u v : ℝ} (hu : 0<u) (huv : u≤v) :
    volume (testPolytope s u v) = ENNReal.ofReal (testVolume s u v) := by
  rw [testPolytope,volume_band _ _ (by fun_prop) (by fun_prop)]
  simp only [sub_zero]
  have width : ∀ᵐ x ∂volume.restrict (positiveSimplex s u),
      ENNReal.ofReal (v-∑ i, x i) = ENNReal.ofReal (v-u) + ENNReal.ofReal (u-∑ i, x i) := by
    filter_upwards [ae_restrict_mem (measurable_positiveSimplex s u)] with x hx
    rw [←ENNReal.ofReal_add (sub_nonneg.mpr huv) (sub_nonneg.mpr hx.2.le)]
    congr 1
    ring
  rw [lintegral_congr_ae width,lintegral_add_left measurable_const,lintegral_const,
    Measure.restrict_apply_univ,volume_positiveSimplex s u hu,simplexSlacks s u hu,
    ←ENNReal.ofReal_mul (sub_nonneg.mpr huv),←ENNReal.ofReal_add
      (mul_nonneg (sub_nonneg.mpr huv) (by positivity)) (by positivity)]
  congr 1
  unfold testVolume
  ring

def highBand₁ (s : ℕ) (u c : ℝ) :=
  band s 1 (fun x => u-∑ i, x i) (fun x => c-∑ i, x i)

def highBand₂ (s γ : ℕ) (c : ℝ) :=
  band s 1 (fun x => c-∑ i, x i) (fun x => c-(∑ i, x i)/(γ:ℝ))

def localPolytope (s γ : ℕ) (u c : ℝ) :=
  band s 1 (fun x => u-∑ i, x i) (fun x => c-(∑ i, x i)/(γ:ℝ))

theorem high_polytope_dissection (s γ : ℕ) (hγ : 0<γ) {u c : ℝ} (huc : u≤c) :
    localPolytope s γ u c = highBand₁ s u c ∪ highBand₂ s γ c ∧
    Disjoint (highBand₁ s u c) (highBand₂ s γ c) := by
  refine ⟨?_,disjoint_left.mpr (fun _ a b => (not_lt_of_ge b.2.1) a.2.2)⟩
  ext ⟨y,x⟩
  by_cases hx : x∈positiveSimplex s 1
  · have gp : (1:ℝ)≤γ := by exact_mod_cast hγ
    have sumpos := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => hx.1 i)
    have divle : (∑ i, x i)/(γ:ℝ) ≤ ∑ i, x i := div_le_self sumpos gp
    simp only [localPolytope,highBand₁,highBand₂,band,mem_setOf_eq,mem_union,mem_Ico,hx,true_and]
    grind
  · simp [localPolytope,highBand₁,highBand₂,band,hx]

theorem volume_highBand₁ (s : ℕ) {u c : ℝ} (huc : u≤c) :
    volume (highBand₁ s u c) = ENNReal.ofReal ((c-u)/s.factorial) := by
  rw [highBand₁,volume_band _ _ (by fun_prop) (by fun_prop)]
  simp only [sub_sub_sub_cancel_right,lintegral_const,Measure.restrict_apply_univ,
    volume_positiveSimplex _ _ zero_lt_one,one_pow,←ENNReal.ofReal_mul (sub_nonneg.mpr huc)]
  congr 1
  ring

private theorem simplexMoment (s : ℕ) :
    ∫⁻ x in positiveSimplex s 1, ENNReal.ofReal (∑ i, x i) =
      ENNReal.ofReal ((s:ℝ)/(s+1).factorial) := by
  let μ := volume.restrict (positiveSimplex s 1)
  let A := ∫⁻ x : Fin s → ℝ, ENNReal.ofReal (∑ i, x i) ∂μ
  have width : ∀ᵐ x ∂μ, ENNReal.ofReal (∑ i, x i) + ENNReal.ofReal (1-∑ i, x i) = 1 := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurable_positiveSimplex s 1)] with x hx
    rw [←ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => hx.1 i) (sub_nonneg.mpr hx.2.le)]
    simp
  have h := lintegral_congr_ae width
  rw [lintegral_add_left (by fun_prop),lintegral_const] at h
  change A + _ = 1*μ univ at h
  rw [show μ univ=volume (positiveSimplex s 1) from Measure.restrict_apply_univ _,one_mul,
    simplexSlacks s 1 zero_lt_one,volume_positiveSimplex _ _ zero_lt_one,one_pow,one_pow] at h
  have val : 1/(s.factorial:ℝ) = (s:ℝ)/(s+1).factorial+1/(s+1).factorial := by
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    field_simp
  rw [val,ENNReal.ofReal_add (by positivity) (by positivity)] at h
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp h

theorem volume_highBand₂ (s γ : ℕ) (hγ : 0<γ) (c : ℝ) :
    volume (highBand₂ s γ c) = ENNReal.ofReal ((1-1/(γ:ℝ))*s/(s+1).factorial) := by
  have gp : (1:ℝ)≤γ := by exact_mod_cast hγ
  have k : 0≤1-1/(γ:ℝ) := sub_nonneg.mpr ((div_le_one (by linarith : 0<(γ:ℝ))).mpr gp)
  rw [highBand₂,volume_band _ _ (by fun_prop) (by fun_prop)]
  simp_rw [show ∀ x : Fin s → ℝ, c-(∑ i, x i)/(γ:ℝ)-(c-∑ i, x i) =
    (1-1/(γ:ℝ))*(∑ i, x i) by intro x; ring, ENNReal.ofReal_mul k]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,simplexMoment,←ENNReal.ofReal_mul k]
  congr 1
  ring

theorem volume_localPolytope (s γ : ℕ) (hγ : 0<γ) {u c : ℝ} (huc : u≤c) :
    volume (localPolytope s γ u c) = ENNReal.ofReal (highVolume s γ u c) := by
  obtain ⟨eq,dis⟩ := high_polytope_dissection s γ hγ huc
  rw [eq,measure_union dis (measurable_band _ _ (by fun_prop) (by fun_prop)),
    volume_highBand₁ s huc,volume_highBand₂ s γ hγ c,←ENNReal.ofReal_add
      (div_nonneg (sub_nonneg.mpr huc) (by positivity))]
  · rfl
  · have gp : (1:ℝ)≤γ := by exact_mod_cast hγ
    have k : 0≤1-1/(γ:ℝ) := sub_nonneg.mpr ((div_le_one (by linarith : 0<(γ:ℝ))).mpr gp)
    positivity

end
end Spread
