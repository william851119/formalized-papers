import RedBlue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace RedBlue.Monochrome
open ConvexHoles Set Filter
open scoped Classical Topology
noncomputable section

def squareRadius (a : Point) : ℝ := (a 0)^2 + (a 1)^2

private def chord (a b : Point) : ℝ := (a 0-b 0)^2+(a 1-b 1)^2

private theorem chord_comm (a b : Point) : chord a b = chord b a := by unfold chord; ring

private theorem chord_pos {a b : Point} (h : a ≠ b) : 0 < chord a b := by
  unfold chord
  by_cases x : a 0=b 0
  · have y : a 1 ≠ b 1 := by
      intro eq
      apply h
      ext i
      fin_cases i <;> assumption
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr y),sq_nonneg (a 0-b 0)]
  · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr x),sq_nonneg (a 1-b 1)]

/-- The signed side test for the centre of the circle, expressed using its
three squared chord lengths. -/
private theorem center_side {a b c : Point} (ha : squareRadius a=squareRadius c)
    (hb : squareRadius b=squareRadius c) :
    4*planarOrientation a b c*planarOrientation c a 0 =
      chord a c*(chord b c+chord a b-chord a c) := by
  let A := chord a c
  let B := chord b c
  let u := (a 0-c 0)*c 0 + (a 1-c 1)*c 1
  let v := (b 0-c 0)*c 0 + (b 1-c 1)*c 1
  let w := (a 0-c 0)*(b 0-c 0) + (a 1-c 1)*(b 1-c 1)
  have ea : A+2*u=0 := by dsimp [A,u,chord,squareRadius] at *; linarith only [ha]
  have eb : B+2*v=0 := by dsimp [B,v,chord,squareRadius] at *; linarith only [hb]
  have ew : chord a b=A+B-2*w := by dsimp [A,B,w,chord]; ring
  have id_ : planarOrientation a b c*planarOrientation c a 0=u*w-v*A := by
    dsimp [u,v,w,A,planarOrientation,chord]
    ring
  rw [ew]
  change 4*planarOrientation a b c*planarOrientation c a 0 = A*(B+(A+B-2*w)-A)
  linear_combination 4*id_ + 2*w*ea - 2*A*eb

private theorem signed_interior {a b c q : Point}
    (hab : 0<planarOrientation a b c*planarOrientation a b q)
    (hbc : 0<planarOrientation a b c*planarOrientation b c q)
    (hca : 0<planarOrientation a b c*planarOrientation c a q) :
    q∈convInterior ({a,b,c}:Set Point) := by
  let t := planarOrientation a b c
  let F (u v : Point) (x : Point) := t*planarOrientation u v x
  have ct (u v : Point) : Continuous (F u v) := by
    change Continuous (fun x : Point => t*((v 0-u 0)*(x 1-u 1)-(v 1-u 1)*(x 0-u 0)))
    fun_prop
  let S := {x | 0<F a b x} ∩ {x | 0<F b c x} ∩ {x | 0<F c a x}
  have op : IsOpen S := ((isOpen_lt continuous_const (ct a b)).inter
    (isOpen_lt continuous_const (ct b c))).inter (isOpen_lt continuous_const (ct c a))
  have sub : S ⊆ convexHull ℝ ({a,b,c}:Set Point) := by
    rintro x ⟨⟨ab,bc⟩,ca⟩
    change 0 < t*planarOrientation a b x at ab
    change 0 < t*planarOrientation b c x at bc
    change 0 < t*planarOrientation c a x at ca
    by_cases pp : 0<t
    · exact (mem_triangle_iff_sides pp).mpr
        ⟨(pos_of_mul_pos_right ab pp.le).le,(pos_of_mul_pos_right bc pp.le).le,(pos_of_mul_pos_right ca pp.le).le⟩
    · have p : t<0 := lt_of_le_of_ne (le_of_not_gt pp) (fun z => by simp [z] at ab)
      have turn : 0<planarOrientation a c b := by rw [orientation_swap]; exact neg_pos.mpr p
      have rev (u v : Point) : planarOrientation v u x = -planarOrientation u v x := by
        unfold planarOrientation; ring
      have eq : ({a,c,b}:Set Point)={a,b,c} := by ext; simp [or_comm]
      rw [←eq]
      apply (mem_triangle_iff_sides turn).mpr
      exact ⟨rev c a ▸ (neg_nonneg.mpr (neg_of_mul_pos_right ca p.le).le),
        rev b c ▸ (neg_nonneg.mpr (neg_of_mul_pos_right bc p.le).le),
        rev a b ▸ (neg_nonneg.mpr (neg_of_mul_pos_right ab p.le).le)⟩
  exact interior_maximal sub op ⟨⟨hab,hbc⟩,hca⟩

/-- The point opposite a longest side moves into the strict interior under
a sufficiently small contraction toward the circumcentre. -/
private theorem inward_longest {a b c : Point} (ac : a ≠ c) (bc : b ≠ c)
    (ra : squareRadius a=squareRadius c) (rb : squareRadius b=squareRadius c)
    (longa : chord a c ≤ chord a b) (longb : chord b c ≤ chord a b) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, (1-e) • c ∈ convInterior ({a,b,c}:Set Point) := by
  let t := planarOrientation a b c
  have g₁ : 0<t*planarOrientation c a 0 := by
    have id_ := center_side ra rb
    have p := mul_pos (chord_pos ac) (show 0 < chord b c+chord a b-chord a c by linarith [chord_pos bc])
    change 0 < planarOrientation a b c*_
    linarith only [id_,p]
  have g₂ : 0<t*planarOrientation b c 0 := by
    have id_ := center_side rb ra
    rw [chord_comm b a] at id_
    have rev : planarOrientation b a c*planarOrientation c b 0 = t*planarOrientation b c 0 := by
      dsimp [t,planarOrientation]
      ring
    rw [mul_assoc,rev] at id_
    have p := mul_pos (chord_pos bc) (show 0 < chord a c+chord a b-chord b c by linarith [chord_pos ac])
    linarith only [id_,p]
  have tne : t≠0 := fun h => by simp [h] at g₁
  have ct : Continuous (fun e : ℝ => t*planarOrientation a b ((1-e) • c)) := by
    change Continuous (fun e : ℝ => t*((b 0-a 0)*((1-e)*c 1-a 1)-(b 1-a 1)*((1-e)*c 0-a 0)))
    fun_prop
  have near : ∀ᶠ e : ℝ in 𝓝 0, 0<t*planarOrientation a b ((1-e) • c) := by
    apply (isOpen_lt continuous_const ct).mem_nhds
    simpa [t] using (mul_self_pos.mpr tne)
  filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e he epos
  change 0<e at epos
  apply signed_interior he
  · have f : planarOrientation b c ((1-e) • c) = e*planarOrientation b c 0 := by
      dsimp [planarOrientation]
      ring
    rw [f,mul_left_comm]
    exact mul_pos epos g₂
  · have f : planarOrientation c a ((1-e) • c) = e*planarOrientation c a 0 := by
      dsimp [planarOrientation]
      ring
    rw [f,mul_left_comm]
    exact mul_pos epos g₁

/-- For any inscribed triangle, at least one of its three radially displaced
vertices enters its strict interior. -/
theorem inward_triple {ι : Type*} (p : ι → Point) (inj : Function.Injective p)
    (unit : ∀ i, squareRadius (p i)=1) {i j k : ι} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∃ z : ι, (1-e) • p z ∈ convInterior ({p i,p j,p k}:Set Point) := by
  have cycle (a b c : Point) : ({b,c,a}:Set Point)={a,b,c} := by ext; simp [or_comm,or_left_comm]
  have eqr (a b : ι) : squareRadius (p a)=squareRadius (p b) := (unit a).trans (unit b).symm
  by_cases h₁ : chord (p i) (p k) ≤ chord (p i) (p j)
  · by_cases h₂ : chord (p j) (p k) ≤ chord (p i) (p j)
    · filter_upwards [inward_longest (inj.ne ik) (inj.ne jk) (eqr i k) (eqr j k) h₁ h₂] with e h
      exact ⟨k,h⟩
    · have h₃ : chord (p j) (p i) ≤ chord (p j) (p k) := by
        rw [chord_comm (p j) (p i)]
        exact le_of_not_ge h₂
      have h₄ : chord (p k) (p i) ≤ chord (p j) (p k) := by
        rw [chord_comm (p k) (p i)]
        exact h₁.trans (le_of_not_ge h₂)
      filter_upwards [inward_longest (inj.ne ij.symm) (inj.ne ik.symm) (eqr j i) (eqr k i) h₃ h₄] with e h
      exact ⟨i,cycle (p i) (p j) (p k) ▸ h⟩
  · by_cases h₂ : chord (p j) (p k) ≤ chord (p i) (p k)
    · have h₃ : chord (p k) (p j) ≤ chord (p k) (p i) := by
        simpa only [chord_comm (p k) (p j),chord_comm (p k) (p i)] using h₂
      have h₄ : chord (p i) (p j) ≤ chord (p k) (p i) := by
        rw [chord_comm (p k) (p i)]
        exact le_of_not_ge h₁
      filter_upwards [inward_longest (inj.ne jk.symm) (inj.ne ij) (eqr k j) (eqr i j) h₃ h₄] with e h
      exact ⟨j,(cycle (p k) (p i) (p j)).symm ▸ h⟩
    · have h₃ : chord (p j) (p i) ≤ chord (p j) (p k) := by
        rw [chord_comm (p j) (p i)]
        exact (le_of_not_ge h₁).trans (le_of_not_ge h₂)
      have h₄ : chord (p k) (p i) ≤ chord (p j) (p k) := by
        rw [chord_comm (p k) (p i)]
        exact le_of_not_ge h₂
      filter_upwards [inward_longest (inj.ne ij.symm) (inj.ne ik.symm) (eqr j i) (eqr k i) h₃ h₄] with e h
      exact ⟨i,cycle (p i) (p j) (p k) ▸ h⟩

end
end RedBlue.Monochrome
