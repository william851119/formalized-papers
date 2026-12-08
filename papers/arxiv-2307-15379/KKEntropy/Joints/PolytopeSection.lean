import KKEntropy.Joints.PolytopeArea

namespace KKEntropy.Joints
open MeasureTheory Set
open scoped Classical
noncomputable section
variable {k : ℕ}

def paired (p q : ℝ) (t : Fin k→ℝ) : Fin (k+2)→ℝ := Fin.cons p (Fin.cons q t)

def sectionAt (p q : ℝ) (β γ : Fin k→ℝ) : Set (ℝ×ℝ) :=
  {z | paired z.1 z.2 γ∈S (paired p q β) 1}

def available (γ : Fin k→ℝ) := 1-∑ i, γ i

private def restrictions (β γ : Fin k→ℝ) := insert (available γ)
  (Finset.univ.image fun i => available γ+γ i-γ i/β i)

def sectionCut (β γ : Fin k→ℝ) := (restrictions β γ).min' (Finset.insert_nonempty ..)

theorem le_sectionCut {β γ : Fin k→ℝ} {s : ℝ} : s≤sectionCut β γ ↔
    s≤available γ ∧ ∀ i, s≤available γ+γ i-γ i/β i := by
  simp [sectionCut,Finset.le_min'_iff,restrictions]

theorem cut_le_available (β γ : Fin k→ℝ) : sectionCut β γ≤available γ :=
  (le_sectionCut.mp le_rfl).1

private theorem mem_section (p q : ℝ) (β γ : Fin k→ℝ) (z : ℝ×ℝ) : z∈sectionAt p q β γ ↔
    (0≤z.1 ∧ 0≤z.2 ∧ ∀ i, 0≤γ i) ∧ z.1+z.2+(∑ i,γ i)≤1 ∧
      z.1+p*(z.2+∑ i,γ i)≤p ∧ z.2+q*(z.1+∑ i,γ i)≤q ∧
      ∀ i, γ i+β i*(z.1+z.2+(∑ j,γ j)-γ i)≤β i := by
  simp only [sectionAt,paired,S,mem_setOf_eq,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  ring_nf

theorem section_eq {p q : ℝ} {β γ : Fin k→ℝ} (hp : ∀ i, 0<β i) (hg : ∀ i, 0≤γ i) :
    sectionAt p q β γ=sectionPolygon (available γ) (sectionCut β γ) p q := by
  ext z
  rw [mem_section]
  change _ ↔ 0≤z.1 ∧ 0≤z.2 ∧ z.1+z.2≤sectionCut β γ ∧
    z.1+p*z.2≤p*available γ ∧ z.2+q*z.1≤q*available γ
  rw [le_sectionCut]
  have cond (i : Fin k) : z.1+z.2≤available γ+γ i-γ i/β i ↔
      γ i+β i*(z.1+z.2+(∑ j,γ j)-γ i)≤β i := by
    rw [le_sub_comm,div_le_iff₀ (hp i)]
    dsimp only [available]
    constructor <;> intro h <;> linarith
  simp_rw [cond]
  unfold available
  constructor
  · rintro ⟨⟨x,y,_⟩,cut,c1,c2,h⟩
    exact ⟨x,y,⟨by linarith,h⟩,by linarith,by linarith⟩
  · rintro ⟨x,y,⟨cut,h⟩,c1,c2⟩
    exact ⟨⟨x,y,hg⟩,by linarith,by linarith,by linarith,h⟩

theorem section_eq_empty_of_neg {p q : ℝ} {β γ : Fin k→ℝ} {i : Fin k} (hi : γ i<0) :
    sectionAt p q β γ=∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hz => hi.not_ge (((mem_section ..).mp hz).1.2.2 i)

theorem polygon_eq_empty_of_neg (u p q : ℝ) {r : ℝ} (hr : r<0) : sectionPolygon u r p q=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  exact hr.not_ge ((add_nonneg hz.1 hz.2.1).trans hz.2.2.1)

@[simp] theorem available_zero : available (0 : Fin k→ℝ)=1 := by simp [available]

@[simp] theorem sectionCut_zero (β : Fin k→ℝ) : sectionCut β 0=1 := by
  apply le_antisymm
  · simpa using cut_le_available β 0
  · simp [le_sectionCut]

/-- Claim 3.12, for the actual two-dimensional sections at an arbitrary tail. -/
theorem claim3_12 {p q : ℝ} (hp : p∈Icc 0 1) (hq : q∈Icc 0 1) (β γ : Fin k→ℝ) (hβ : ∀ i, 0<β i) :
    volume.real (sectionAt p q β γ)≤volume.real (sectionAt ((p+q)/2) ((p+q)/2) β γ) := by
  by_cases hg : ∀ i, 0≤γ i
  · rw [section_eq hβ hg,section_eq hβ hg]
    rcases le_or_gt 0 (sectionCut β γ) with cut|cut
    · exact section_area_midpoint cut (cut_le_available ..) hp hq
    · simp only [polygon_eq_empty_of_neg _ _ _ cut,le_refl]
  · push Not at hg
    obtain ⟨i,hi⟩ := hg
    simp only [section_eq_empty_of_neg hi,le_refl]

theorem claim3_12_strict {p q : ℝ} (hp : p∈Icc 0 1) (hq : q∈Icc 0 1) (diff : p≠q)
    (β : Fin k→ℝ) (hβ : ∀ i, 0<β i) :
    volume.real (sectionAt p q β 0)<volume.real (sectionAt ((p+q)/2) ((p+q)/2) β 0) := by
  have hg : ∀ i, 0≤(0 : Fin k→ℝ) i := fun _ => le_rfl
  rw [section_eq hβ hg,section_eq hβ hg,available_zero,sectionCut_zero]
  exact full_area_strict hp hq diff

end
end KKEntropy.Joints
