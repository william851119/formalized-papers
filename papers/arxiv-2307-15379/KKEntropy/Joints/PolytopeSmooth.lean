import KKEntropy.Joints.PolytopeStrict
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

namespace KKEntropy.Joints
open MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {k : ℕ}

private theorem preserving_cons (k : ℕ) :
    MeasurePreserving (fun z : ℝ×(Fin k→ℝ) => (Fin.cons z.1 z.2 : Fin (k+1)→ℝ)) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).symm
  have h : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).symm _
  have eq : (↑e : ℝ×(Fin k→ℝ) → Fin (k+1)→ℝ)=fun z => Fin.cons z.1 z.2 := by
    funext z
    exact Fin.insertNth_zero' z.1 z.2
  rwa [eq] at h

private def join (z : (ℝ×ℝ)×(Fin k→ℝ)) := paired z.1.1 z.1.2 z.2

private theorem preserving_join (k : ℕ) : MeasurePreserving (join (k := k)) :=
  (preserving_cons (k+1)).comp (((MeasurePreserving.id volume).prod (preserving_cons k)).comp
    volume_preserving_prodAssoc)

theorem measurable_section_vol (p q : ℝ) (β : Fin k→ℝ) :
    Measurable (fun γ => volume (sectionAt p q β γ)) :=
  measurable_measure_prodMk_right ((isClosed_S _ _).measurableSet.preimage (preserving_join k).measurable)

theorem poly_fubini (p q : ℝ) (β : Fin k→ℝ) :
    volume (S (paired p q β) 1)=∫⁻ γ, volume (sectionAt p q β γ) := by
  rw [←(preserving_join k).measure_preimage (isClosed_S _ _).measurableSet.nullMeasurableSet]
  exact Measure.prod_apply_symm ((isClosed_S _ _).measurableSet.preimage (preserving_join k).measurable)

theorem section_vol_ne_top (p q : ℝ) (β γ : Fin k→ℝ) : volume (sectionAt p q β γ)≠⊤ := by
  have incl : sectionAt p q β γ⊆Icc (0,0) (1,1) := by
    intro z hz
    have h := S_subset_box (paired p q β) 1 hz
    exact ⟨⟨h.1 0,h.1 (Fin.succ 0)⟩,⟨h.2 0,h.2 (Fin.succ 0)⟩⟩
  exact ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono incl)

/-- Integrating Claim 3.12 gives strict improvement in any unequal positive pair. -/
theorem paired_smoothing_strict {p q : ℝ} (hp : p∈Icc 0 1) (hq : q∈Icc 0 1)
    (diff : p≠q) (β : Fin k→ℝ) (hβ : ∀ i, 0<β i) :
    polyVolume (paired p q β) 1 < polyVolume (paired ((p+q)/2) ((p+q)/2) β) 1 := by
  let m := (p+q)/2
  let f (γ : Fin k→ℝ) := volume (sectionAt p q β γ)
  let g (γ : Fin k→ℝ) := volume (sectionAt m m β γ)
  have le (γ) : f γ≤g γ := (ENNReal.toReal_le_toReal (section_vol_ne_top p q β γ)
    (section_vol_ne_top m m β γ)).mp (claim3_12 hp hq β γ hβ)
  apply (ENNReal.toReal_lt_toReal (volume_S_ne_top (paired p q β) 1) (volume_S_ne_top (paired m m β) 1)).mpr
  rw [poly_fubini,poly_fubini]
  apply lt_of_le_of_ne (lintegral_mono le)
  intro heq
  have fin : (∫⁻ γ, f γ)≠⊤ := by simpa only [f,←poly_fubini] using volume_S_ne_top (paired p q β) 1
  have same := ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ le) fin (measurable_section_vol m m β).aemeasurable heq.ge
  have null : volume {γ | volume.real (sectionAt p q β γ)<volume.real (sectionAt m m β γ)}=0 := by
    have almost : ∀ᵐ γ ∂volume, ¬(f γ).toReal<(g γ).toReal := by
      filter_upwards [same] with γ h
      rw [h]
      exact lt_irrefl _
    change volume {γ | (f γ).toReal<(g γ).toReal}=0
    simpa only [not_not] using ae_iff.mp almost
  exact (positive_strict_sections hp hq diff β hβ).ne' null

end
end KKEntropy.Joints
