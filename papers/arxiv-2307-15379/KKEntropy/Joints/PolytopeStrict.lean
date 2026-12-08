import KKEntropy.Joints.PolytopeSection
import Mathlib.Topology.Order.Lattice
import Mathlib.MeasureTheory.Measure.OpenPos

namespace KKEntropy.Joints
open MeasureTheory Set Finset
open scoped Classical Topology
noncomputable section
variable {k : ℕ}

private def tailLimit (β γ : Fin k→ℝ) : Option (Fin k)→ℝ
  | none => available γ
  | some i => available γ+γ i-γ i/β i

theorem continuous_sectionCut (β : Fin k→ℝ) : Continuous (sectionCut β) := by
  let t := (univ : Finset (Option (Fin k)))
  have nonempty : t.Nonempty := ⟨none,mem_univ _⟩
  have eq (γ : Fin k→ℝ) : sectionCut β γ=t.inf' nonempty (tailLimit β γ) := by
    have iff (z : ℝ) : z≤sectionCut β γ ↔ z≤t.inf' nonempty (tailLimit β γ) := by
      rw [le_sectionCut,le_inf'_iff]
      simp [t,Option.forall,tailLimit]
    exact le_antisymm ((iff _).mp le_rfl) ((iff _).mpr le_rfl)
  simp_rw [funext eq]
  apply Continuous.finset_inf'_apply nonempty
  intro i _
  cases i <;> simp only [tailLimit,available] <;> fun_prop

private def areaForm (p q : ℝ) (β γ : Fin k→ℝ) :=
  let u := available γ
  let c := min (sectionCut β γ) (corner u p q)
  c^2/2-capArea u p c-capArea u q c

private theorem continuous_areaForm (p q : ℝ) (β : Fin k→ℝ) : Continuous (areaForm p q β) := by
  have hc := continuous_sectionCut β
  by_cases h : p*q=1 <;> unfold areaForm corner capArea available <;> simp only [h,↓reduceIte] <;> fun_prop

private theorem areaForm_eq {β γ : Fin k→ℝ} (hβ : ∀ i, 0<β i) (hγ : ∀ i, 0≤γ i)
    (cut : 0≤sectionCut β γ) {p q : ℝ} (hp : p∈Set.Icc 0 1) (hq : q∈Set.Icc 0 1) :
    areaForm p q β γ=volume.real (sectionAt p q β γ) := by
  rw [section_eq hβ hγ,section_area cut (cut_le_available ..) hp hq]
  rfl

/-- Strictness at the zero tail persists on a positive-volume set of tails. -/
theorem positive_strict_sections {p q : ℝ} (hp : p∈Set.Icc 0 1) (hq : q∈Set.Icc 0 1) (diff : p≠q)
    (β : Fin k→ℝ) (hβ : ∀ i, 0<β i) :
    0<volume {γ : Fin k→ℝ | volume.real (sectionAt p q β γ)<
      volume.real (sectionAt ((p+q)/2) ((p+q)/2) β γ)} := by
  let m := (p+q)/2
  have hm : m∈Set.Icc (0:ℝ) 1 := ⟨by dsimp [m]; linarith [hp.1,hq.1],by dsimp [m]; linarith [hp.2,hq.2]⟩
  let U : Set (Fin k→ℝ) := {γ | 0<sectionCut β γ} ∩ {γ | areaForm p q β γ<areaForm m m β γ}
  have openU : IsOpen U := (isOpen_lt continuous_const (continuous_sectionCut β)).inter
    (isOpen_lt (continuous_areaForm ..) (continuous_areaForm ..))
  have zero : (0:Fin k→ℝ)∈U := by
    have nz : 0<sectionCut β 0 := by simp
    refine ⟨nz,?_⟩
    change areaForm p q β 0 < areaForm m m β 0
    have zerop : ∀ i, 0≤(0 : Fin k→ℝ) i := fun _ => le_rfl
    rw [areaForm_eq hβ zerop nz.le hp hq,areaForm_eq hβ zerop nz.le hm hm]
    exact claim3_12_strict hp hq diff β hβ
  let O : Set (Fin k→ℝ) := U ∩ {γ | ∀ i, 0<γ i}
  have openO : IsOpen O := by
    apply openU.inter
    rw [setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  obtain ⟨ε,hε,ball⟩ := Metric.isOpen_iff.mp openU 0 zero
  let γ0 : Fin k→ℝ := fun _ => ε/2
  have posO : 0<volume O := by
    apply openO.measure_pos volume
    refine ⟨γ0,ball ?_,fun _ => half_pos hε⟩
    apply (dist_pi_lt_iff hε).mpr
    intro i
    change dist (ε/2) (0:ℝ)<ε
    rw [Real.dist_eq,sub_zero,abs_of_pos (half_pos hε)]
    linarith
  apply lt_of_lt_of_le posO (measure_mono ?_)
  rintro γ ⟨⟨cut,strict⟩,pos⟩
  have nonneg (i) := (pos i).le
  change volume.real (sectionAt p q β γ)<volume.real (sectionAt m m β γ)
  rw [←areaForm_eq hβ nonneg cut.le hp hq,←areaForm_eq hβ nonneg cut.le hm hm]
  exact strict

end
end KKEntropy.Joints
