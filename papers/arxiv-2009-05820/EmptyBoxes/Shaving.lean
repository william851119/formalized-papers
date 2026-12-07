import EmptyBoxes.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

namespace EmptyBoxes
open Finset
variable {d : ℕ}

private theorem exists_dominant (hd : 0 < d) (x : Point d) : ∃ i, |x i| = ‖x‖ := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun j => |x j|) univ_nonempty
  refine ⟨i, le_antisymm (by simpa using norm_le_pi_norm x i) ?_⟩
  exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => by simpa using hi j (mem_univ j)

/-- A dominant coordinate of a displacement, with a fixed choice at ties. -/
noncomputable def dominant (hd : 0 < d) (x : Point d) : Fin d :=
  (exists_dominant hd x).choose

theorem dominant_spec (hd : 0 < d) (x : Point d) : |x (dominant hd x)| = ‖x‖ :=
  (exists_dominant hd x).choose_spec

private noncomputable def side {α : Type*} (Q : Finset α) (r : α → ℝ) : ℝ :=
  (insert 1 (Q.image r)).min' (insert_nonempty ..)

private theorem side_spec {α : Type*} (Q : Finset α) (r : α → ℝ)
    (h : ∀ x ∈ Q, 0 < r x ∧ r x ≤ 1) :
    0 < side Q r ∧ side Q r ≤ 1 ∧ (∀ x ∈ Q, side Q r ≤ r x) ∧
      (∏ x ∈ Q, √(r x)) ≤ √(side Q r) := by
  classical
  let S := insert (1:ℝ) (Q.image r)
  have hm : side Q r ∈ S := min'_mem ..
  have hl : ∀ v ∈ S, side Q r ≤ v := fun v hv => min'_le _ _ hv
  have hpos : 0 < side Q r := by
    rcases mem_insert.mp hm with a|a
    · rw [a]; norm_num
    · obtain ⟨x,hx,e⟩ := mem_image.mp a
      exact e ▸ (h x hx).1
  refine ⟨hpos, hl _ (mem_insert_self ..), fun x hx => hl _ (mem_insert_of_mem (mem_image_of_mem r hx)), ?_⟩
  have hone : ∀ x ∈ Q, √(r x) ≤ 1 := fun x hx => by
    simpa using Real.sqrt_le_sqrt (h x hx).2
  rcases mem_insert.mp hm with a|a
  · rw [a,Real.sqrt_one]
    exact prod_le_one (fun _ _ => Real.sqrt_nonneg _) hone
  · obtain ⟨x,hx,e⟩ := mem_image.mp a
    rw [← e,← prod_erase_mul Q (fun y => √(r y)) hx]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) <|
      prod_le_one (fun _ _ => Real.sqrt_nonneg _) (fun y hy => hone y (mem_of_mem_erase hy))

/-- The two face minima in one coordinate give inequalities (3) and (4). -/
theorem shave_coordinate {a b δ u v : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hv : 0 ≤ v) (ua : u ≤ √a) (vb : v ≤ √b) :
    2*δ*(u*v) ≤ δ*a + δ*b := by
  have hmul := mul_le_mul ua vb hv (Real.sqrt_nonneg a)
  have hmean : 2 * (√a * √b) ≤ a+b := by
    nlinarith [sq_nonneg (√a-√b), Real.sq_sqrt ha,Real.sq_sqrt hb]
  nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr (le_trans (by linarith : 2*(u*v) ≤ 2*(√a*√b)) hmean))]

/-- Lemma 4, in the original coordinates. Each face stops at the nearest assigned
point or at the original face if no point is assigned to it. -/
theorem lemma4 (hd : 0 < d) (P : Finset (Point d)) (t : Point d) {δ : ℝ}
    (hδ : 0 < δ) (ht : ∀ i, δ ≤ t i ∧ t i ≤ 1-δ) (avoid : t ∉ P) :
    ∃ b : Box d, b.InUnit ∧ b.EmptyOf P ∧
      (2*δ)^d * (∏ p ∈ P.filter (fun p => ‖p-t‖ ≤ δ), √(‖p-t‖/δ)) ≤ b.vol := by
  classical
  let Q := P.filter (fun p => ‖p-t‖ ≤ δ)
  let idx (p : Point d) := dominant hd (p-t)
  let r (p : Point d) := ‖p-t‖/δ
  let points (i : Fin d) := Q.filter (fun p => idx p = i)
  let pos (p : Point d) : Prop := t (idx p) ≤ p (idx p)
  let plus i := (points i).filter pos
  let minus i := (points i).filter (fun p => ¬pos p)
  have hr : ∀ p ∈ Q, 0 < r p ∧ r p ≤ 1 := by
    intro p hp
    obtain ⟨hpP,hpδ⟩ := mem_filter.mp hp
    exact ⟨div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun e => avoid (e ▸ hpP))) hδ,
      (div_le_one hδ).mpr hpδ⟩
  have hplus i := side_spec (plus i) r (fun p hp => hr p (mem_filter.mp (mem_filter.mp hp).1).1)
  have hminus i := side_spec (minus i) r (fun p hp => hr p (mem_filter.mp (mem_filter.mp hp).1).1)
  let b : Box d := ⟨fun i => t i - δ * side (minus i) r, fun i => t i + δ * side (plus i) r⟩
  refine ⟨b,?_,?_,?_⟩
  · intro i
    change 0 ≤ t i-δ*_ ∧ t i-δ*_ < t i+δ*_ ∧ t i+δ*_ ≤ 1
    obtain ⟨hlo,hhi⟩ := ht i
    obtain ⟨a,aa,_⟩ := hminus i
    obtain ⟨c,cc,_⟩ := hplus i
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left aa hδ.le],
      by nlinarith [mul_pos hδ a, mul_pos hδ c], by nlinarith [mul_le_mul_of_nonneg_left cc hδ.le]⟩
  · intro p hp inside
    let i := idx p
    have hnorm : |p i-t i| = ‖p-t‖ := dominant_spec hd (p-t)
    obtain ⟨hlo,hhi⟩ := inside i
    change t i - δ * side (minus i) r < p i at hlo
    change p i < t i + δ * side (plus i) r at hhi
    have hpos := (hplus i).2.1
    have hneg := (hminus i).2.1
    have hQ : p ∈ Q := by
      refine mem_filter.mpr ⟨hp,?_⟩
      rw [← hnorm,abs_le]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hneg hδ.le,mul_le_mul_of_nonneg_left hpos hδ.le]
    have hi : p ∈ points i := mem_filter.mpr ⟨hQ,rfl⟩
    by_cases h : pos p
    · have hstop := (hplus i).2.2.1 p (mem_filter.mpr ⟨hi,h⟩)
      change side (plus i) r ≤ ‖p-t‖/δ at hstop
      rw [← hnorm,abs_of_nonneg (sub_nonneg.mpr h)] at hstop
      linarith [(le_div_iff₀ hδ).mp hstop, mul_comm (side (plus i) r) δ]
    · have hstop := (hminus i).2.2.1 p (mem_filter.mpr ⟨hi,h⟩)
      change side (minus i) r ≤ ‖p-t‖/δ at hstop
      rw [← hnorm,abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))] at hstop
      linarith [(le_div_iff₀ hδ).mp hstop, mul_comm (side (minus i) r) δ]
  · change (2*δ)^d * (∏ p ∈ Q, √(r p)) ≤ ∏ i, (b.hi i-b.lo i)
    rw [← prod_fiberwise Q idx (fun p => √(r p))]
    have hconst : (2*δ)^d = ∏ _ : Fin d, (2*δ) := by simp
    rw [hconst,←prod_mul_distrib]
    apply prod_le_prod
    · intro i _
      positivity
    · intro i _
      change 2*δ*(∏ p ∈ points i, √(r p)) ≤ (t i + δ*side (plus i) r) - (t i - δ*side (minus i) r)
      rw [← prod_filter_mul_prod_filter_not (points i) pos]
      linarith [shave_coordinate hδ (hplus i).1.le (hminus i).1.le
        (prod_nonneg fun _ _ => Real.sqrt_nonneg _)
        (hplus i).2.2.2 (hminus i).2.2.2]

end EmptyBoxes
