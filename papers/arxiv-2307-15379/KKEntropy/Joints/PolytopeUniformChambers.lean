import KKEntropy.Joints.Polytope
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace KKEntropy.Joints.UniformVolume
open MeasureTheory Set Finset Function
open scoped ENNReal Classical
noncomputable section
variable {d : ℕ}

def chamber (σ : Equiv.Perm (Fin d)) : Set (Fin d→ℝ) := {x | Antitone (x ∘ σ)}

theorem closed_chamber (σ : Equiv.Perm (Fin d)) : IsClosed (chamber σ) := by
  change IsClosed {x : Fin d→ℝ | ∀ i j : Fin d, i≤j → x (σ j)≤x (σ i)}
  simp only [setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le (continuous_apply _) (continuous_apply _)

private theorem ae_distinct : ∀ᵐ x : Fin d→ℝ, Injective x := by
  classical
  change ∀ᵐ x : Fin d→ℝ, ∀ (i j : Fin d), x i=x j → i=j
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases eq : i=j
  · exact Filter.Eventually.of_forall fun _ _ => eq
  let f : (Fin d→ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i - LinearMap.proj j
  have proper : LinearMap.ker f ≠ ⊤ := by
    intro h
    have v : Pi.single i (1:ℝ) ∈ LinearMap.ker f := h ▸ Submodule.mem_top
    simp [f,Ne.symm eq] at v
  rw [ae_iff]
  apply measure_mono_null _ (Measure.addHaar_submodule volume _ proper)
  intro x hx
  have ex : x i=x j := by simpa [eq] using hx
  simpa [f,LinearMap.mem_ker] using sub_eq_zero.mpr ex

/-- A symmetric measurable region is tiled by the coordinate-ordering chambers;
ties occur on a finite union of hyperplanes of measure zero. -/
theorem chamber_volume (R : Set (Fin d→ℝ)) (meas : MeasurableSet R)
    (symm : ∀ (σ : Equiv.Perm (Fin d)) x, x ∘ σ ∈ R ↔ x∈R) :
    volume R = (Fintype.card (Equiv.Perm (Fin d)) : ℝ≥0∞) *
      volume (R ∩ chamber (Equiv.refl _)) := by
  classical
  let cell (σ : Equiv.Perm (Fin d)) := R ∩ chamber σ
  have allcells : (⋃σ,cell σ) = R := by
    ext x
    simp only [cell,mem_iUnion,mem_inter_iff]
    constructor
    · rintro ⟨_,h,_⟩; exact h
    · intro h
      exact ⟨Tuple.sort (fun i => OrderDual.toDual (x i)),h,
        Tuple.monotone_sort (fun i => OrderDual.toDual (x i))⟩
  have disj : Pairwise (AEDisjoint volume on cell) := by
    intro σ τ ne
    change volume (cell σ ∩ cell τ)=0
    have hnull : ∀ᵐ x, x∉cell σ ∩ cell τ := by
      filter_upwards [ae_distinct (d := d)] with x hx h
      have agree := Tuple.unique_antitone h.1.2 h.2.2
      exact ne (Equiv.ext fun i => hx (congrFun agree i))
    simpa using ae_iff.mp hnull
  have cm (σ) : MeasurableSet (cell σ) := meas.inter (closed_chamber σ).measurableSet
  have same (σ : Equiv.Perm (Fin d)) : volume (cell σ) = volume (cell (Equiv.refl _)) := by
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) σ.symm
    have eapply (x : Fin d→ℝ) : e x = x ∘ σ := by
      funext i
      have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin d => ℝ) σ.symm x (σ i)
      simpa [e] using h
    have pre : e ⁻¹' cell (Equiv.refl _) = cell σ := by
      ext x
      simp only [Set.mem_preimage,eapply,cell,mem_inter_iff,symm σ x,chamber,mem_setOf_eq,
        Equiv.coe_refl,Function.comp_id]
    rw [←pre]
    exact (volume_measurePreserving_piCongrLeft (fun _ : Fin d => ℝ) σ.symm).measure_preimage
      (cm _).nullMeasurableSet
  calc
    volume R = volume (⋃σ,cell σ) := congrArg _ allcells.symm
    _ = ∑' σ, volume (cell σ) := measure_iUnion₀ disj (fun σ => (cm σ).nullMeasurableSet)
    _ = _ := by simp [same,cell]

end
end KKEntropy.Joints.UniformVolume
