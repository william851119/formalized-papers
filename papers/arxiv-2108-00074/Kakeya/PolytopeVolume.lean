import Kakeya.SimplexVolume
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The disjoint polytope decomposition and its Lebesgue volumes in Figure 1. -/

namespace Kakeya
open Set MeasureTheory
open scoped ENNReal
noncomputable section

/-- The coordinates are displayed as (vertical, horizontal). -/
def highPolytope (s : ℕ) (q : ℝ) : Set (ℝ × (Fin s → ℝ)) :=
  {z | z.2 ∈ positiveSimplex s 1 ∧ 2-1/q-(∑ i, z.2 i) ≤ z.1 ∧ z.1 < 2-1/q-(∑ i, z.2 i)/q}

def simplexCylinder (s : ℕ) (q : ℝ) : Set (ℝ × (Fin s → ℝ)) :=
  Ioc (1-1/q) (2-2/q) ×ˢ positiveSimplex s 1

def simplexBand (s : ℕ) (l h : (Fin s → ℝ) → ℝ) : Set (ℝ × (Fin s → ℝ)) :=
  {z | z.2 ∈ positiveSimplex s 1 ∧ l z.2 < z.1 ∧ z.1 < h z.2}

def lowerSimplex (s : ℕ) (q : ℝ) : Set (ℝ × (Fin s → ℝ)) :=
  simplexBand s (fun _ => 1-1/q) (fun x => 2-1/q-∑ i, x i)

def upperSimplex (s : ℕ) (q : ℝ) : Set (ℝ × (Fin s → ℝ)) :=
  simplexBand s (fun _ => 2-2/q) (fun x => 2-1/q-(∑ i, x i)/q)

private theorem measurable_band {s : ℕ} {l h : (Fin s → ℝ) → ℝ} (ml : Measurable l)
    (mh : Measurable h) : MeasurableSet (simplexBand s l h) :=
  ((measurable_positiveSimplex s 1).preimage measurable_snd).inter
    ((measurableSet_lt (ml.comp measurable_snd) measurable_fst).inter
      (measurableSet_lt measurable_fst (mh.comp measurable_snd)))

theorem polytope_dissection (s : ℕ) (q : ℝ) (hq : 1<q) :
    highPolytope s q ∪ lowerSimplex s q = simplexCylinder s q ∪ upperSimplex s q ∧
      Disjoint (highPolytope s q) (lowerSimplex s q) ∧
      Disjoint (simplexCylinder s q) (upperSimplex s q) := by
  refine ⟨?_, Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_⟩
  · ext z
    obtain ⟨y,x⟩ := z
    by_cases hx : x ∈ positiveSimplex s 1
    · have t0 : 0 ≤ ∑ i, x i := Finset.sum_nonneg (fun i _ => hx.1 i)
      have t1 : ∑ i, x i < 1 := hx.2
      have a : 1-1/q < 2-1/q-∑ i, x i := by linarith
      have b : 2-1/q-(∑ i, x i) ≤ 2-1/q-(∑ i, x i)/q := by
        have e : (∑ i, x i)/q ≤ ∑ i, x i := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
        linarith
      have c : 2-2/q < 2-1/q-(∑ i, x i)/q := by
        have e := div_lt_div_of_pos_right t1 (by linarith : 0<q)
        rw [show 2/q=1/q+1/q by ring]
        linarith
      have d : 1-1/q < 2-2/q := by
        rw [show 2/q=1/q+1/q by ring]
        have e := (div_lt_one (by linarith : 0<q)).mpr hq
        linarith
      simp only [mem_union, highPolytope, lowerSimplex, upperSimplex, simplexBand,
        simplexCylinder, mem_setOf_eq, mem_prod, mem_Ioc, hx, true_and, and_true]
      grind
    · simp [highPolytope, lowerSimplex, upperSimplex, simplexCylinder, simplexBand, hx]
  · rintro ⟨y,x⟩ h k
    exact (not_lt_of_ge h.2.1) k.2.2
  · rintro ⟨y,x⟩ h k
    exact (not_lt_of_ge h.1.2) k.2.1

private def simplexSlack (s : ℕ) (x : Fin s → ℝ) : ℝ≥0∞ :=
  (positiveSimplex s 1).indicator (fun u => ENNReal.ofReal (1-∑ i, u i)) x

private theorem integral_simplexSlack (s : ℕ) :
    ∫⁻ x, simplexSlack s x = ENNReal.ofReal (1/(s+1).factorial) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s+1) => ℝ) 0).symm
  have mp : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ : Fin (s+1) => ℝ) 0).symm _
  let S := e ⁻¹' positiveSimplex (s+1) 1
  have ms : MeasurableSet S := (measurable_positiveSimplex _ _).preimage e.measurable
  have mem (y : ℝ) (x : Fin s → ℝ) :
      (y,x) ∈ S ↔ 0≤y ∧ (∀ i, 0≤x i) ∧ y + ∑ i, x i < 1 := by
    change e (y,x) ∈ positiveSimplex _ _ ↔ _
    have cons : e (y,x) = Fin.cons y x := by exact Fin.insertNth_zero' y x
    simp only [cons,positiveSimplex,mem_setOf_eq,Fin.forall_fin_succ,Fin.sum_univ_succ,
      Fin.cons_zero,Fin.cons_succ,and_assoc]
  have slice (x : Fin s → ℝ) : volume ((fun y => (y,x)) ⁻¹' S) = simplexSlack s x := by
    by_cases hx : x ∈ positiveSimplex s 1
    · have eq : (fun y => (y,x)) ⁻¹' S = Ico 0 (1-∑ i, x i) := by
        ext y
        simp [mem, hx.1, lt_sub_iff_add_lt]
      rw [eq,Real.volume_Ico,sub_zero,simplexSlack,indicator_of_mem hx]
    · have eq : (fun y => (y,x)) ⁻¹' S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y h
        obtain ⟨hy,hx',sum⟩ := (mem y x).mp h
        exact hx ⟨hx', (le_add_of_nonneg_left hy).trans_lt sum⟩
      rw [eq,measure_empty,simplexSlack,indicator_of_notMem hx]
  have v := volume_positiveSimplex (s+1) 1 zero_lt_one
  rw [one_pow, ← mp.measure_preimage (measurable_positiveSimplex _ _).nullMeasurableSet] at v
  change (volume.prod volume) S = _ at v
  simpa only [Measure.prod_apply_symm ms,slice] using v

private theorem volume_band (s : ℕ) (l h : (Fin s → ℝ) → ℝ) (ml : Measurable l)
    (mh : Measurable h) (a : ℝ) (ha : 0≤a) (width : ∀ x, h x-l x=a*(1-∑ i, x i)) :
    volume (simplexBand s l h) = ENNReal.ofReal (a/(s+1).factorial) := by
  have slice (x : Fin s → ℝ) : volume ((fun y => (y,x)) ⁻¹' simplexBand s l h) =
      ENNReal.ofReal a * simplexSlack s x := by
    by_cases hx : x ∈ positiveSimplex s 1
    · have eq : (fun y => (y,x)) ⁻¹' simplexBand s l h = Ioo (l x) (h x) := by
        ext y
        simp [simplexBand,hx]
      rw [eq,Real.volume_Ioo,width, ENNReal.ofReal_mul ha, simplexSlack, indicator_of_mem hx]
    · have eq : (fun y => (y,x)) ⁻¹' simplexBand s l h = ∅ := by ext y; simp [simplexBand,hx]
      simp [eq,simplexSlack,hx]
  change (volume.prod volume) _ = _
  rw [Measure.prod_apply_symm (measurable_band ml mh)]
  simp_rw [slice]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,integral_simplexSlack,← ENNReal.ofReal_mul ha]
  congr 1
  ring

theorem volume_lowerSimplex (s : ℕ) (q : ℝ) :
    volume (lowerSimplex s q) = ENNReal.ofReal (1/(s+1).factorial) :=
  volume_band s _ _ (by fun_prop) (by fun_prop) 1 zero_le_one (fun _ => by ring)

theorem volume_upperSimplex (s : ℕ) (q : ℝ) (hq : 0<q) :
    volume (upperSimplex s q) = ENNReal.ofReal ((1/q)/(s+1).factorial) :=
  volume_band s _ _ (by fun_prop) (by fun_prop) (1/q) (by positivity) (fun _ => by ring)

theorem volume_simplexCylinder (s : ℕ) (q : ℝ) (hq : 1<q) :
    volume (simplexCylinder s q) = ENNReal.ofReal ((1-1/q)/s.factorial) := by
  have h : 0 ≤ 2-2/q-(1-1/q) := by
    have e := (div_lt_one (by linarith : 0<q)).mpr hq
    rw [show 2/q=1/q+1/q by ring]
    linarith
  change (volume.prod volume) (_ ×ˢ _) = _
  rw [Measure.prod_prod, Real.volume_Ioc, volume_positiveSimplex _ _ zero_lt_one, one_pow,
    ← ENNReal.ofReal_mul h]
  congr 1
  ring

theorem volume_highPolytope (s : ℕ) (q : ℝ) (hq : 1<q) :
    volume (highPolytope s q) = ENNReal.ofReal (s*(1-1/q)/(s+1).factorial) := by
  obtain ⟨eq,hd,he⟩ := polytope_dissection s q hq
  have m1 : MeasurableSet (lowerSimplex s q) := measurable_band (by fun_prop) (by fun_prop)
  have m2 : MeasurableSet (upperSimplex s q) := measurable_band (by fun_prop) (by fun_prop)
  have h := congrArg (fun X => volume X) eq
  simp only [measure_union hd m1,measure_union he m2,volume_lowerSimplex,volume_simplexCylinder _ _ hq,
    volume_upperSimplex _ _ (lt_trans zero_lt_one hq)] at h
  have finite : volume (highPolytope s q) ≠ ⊤ := by
    intro hf
    rw [hf,top_add] at h
    exact (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) h.symm
  have c : 0 ≤ 1-1/q := sub_nonneg.mpr ((div_lt_one (by linarith : 0<q)).mpr hq).le
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add finite ENNReal.ofReal_ne_top,ENNReal.toReal_add ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at h'
  rw [←ENNReal.ofReal_toReal finite]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at h' ⊢
  field_simp at h' ⊢
  linarith

end
end Kakeya
