import ConvexHoles.ChartHole.ScaleFrame

namespace ChartHole
open ConvexHoles Finset Set Function Filter
open scoped Classical Topology
noncomputable section

variable {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem box_hull {R : Fin d → Set ℝ} {x : Space d} {S : Set (Space d)}
    (cover : ∀ p : Space d, (∀ j, p j ∈ R j) → p ∈ S)
    (hx : ∀ j, x j ∈ convexHull ℝ (R j)) : x ∈ convexHull ℝ S := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
  have hpi : x.ofLp ∈ convexHull ℝ (Set.univ.pi R) := mem_convexHull_pi (fun j _ => hx j)
  have img : e x.ofLp ∈ e.toLinearMap '' convexHull ℝ (Set.univ.pi R) := mem_image_of_mem _ hpi
  rw [e.toLinearMap.image_convexHull] at img
  refine convexHull_mono ?_ img
  rintro _ ⟨p, hp, rfl⟩
  exact cover (e p) (fun j => hp j (mem_univ j))

def withAxes (I : Set (Fin d)) (a b : Space d) : Space d :=
  WithLp.toLp 2 (fun j => if j ∈ I then a j else b j)

@[simp] theorem withAxes_coord (I : Set (Fin d)) (a b : Space d) (j : Fin d) :
    withAxes I a b j = if j ∈ I then a j else b j := rfl

/-- Thickening the projected vertices in the unused coordinate directions
makes the positive barycentre an interior point of the horizontal hull. -/
theorem padded_interior {v : ι → Space d} (F : SimplexFrame v)
    (R : Fin d → Finset ℝ) (lo mid hi : Space d)
    (lg : ∀ j, lo j ∈ R j) (hg : ∀ j, hi j ∈ R j)
    (lm : ∀ j, lo j < mid j) (mh : ∀ j, mid j < hi j)
    (vg : ∀ i j, v i j ∈ R j) (p : Space d) (pos : ∀ i, 0 < F.weights p i)
    (S : Set (Space d))
    (cover : ∀ i (x : Space d), (∀ j, x j ∈ R j) → (∀ j ∈ F.axes, x j = v i j) → x ∈ S) :
    withAxes F.axes p mid ∈ convInterior S := by
  let a := withAxes F.axes p mid
  have wp : F.weights a = F.weights p := F.depends _ _ (fun j hj => by simp [a,hj])
  have hpos : ∀ᶠ x in 𝓝 a, ∀ i, 0 < F.weights x i := by
    rw [Filter.eventually_all]
    intro i
    have ct : Continuous (fun x : Space d => F.weights x i) :=
      (continuous_apply i).comp F.weights.continuous_of_finiteDimensional
    exact (isOpen_lt continuous_const ct).mem_nhds (by change 0 < F.weights a i; rw [wp]; exact pos _)
  have hb : ∀ᶠ x in 𝓝 a, ∀ j, j ∉ F.axes → lo j < x j ∧ x j < hi j := by
    rw [Filter.eventually_all]
    intro j
    by_cases hj : j ∈ F.axes
    · exact Eventually.of_forall (fun _ h => (h hj).elim)
    · have ct := (evCoord j).toContinuousLinearMap.continuous
      have l := (isOpen_lt continuous_const ct).mem_nhds (x:=a)
        (show lo j < evCoord j a by simpa [a,hj] using lm j)
      have r := (isOpen_lt ct continuous_const).mem_nhds (x:=a)
        (show evCoord j a < hi j by simpa [a,hj] using mh j)
      filter_upwards [l, r] with x hx hy
      exact fun _ => ⟨hx,hy⟩
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hpos,hb] with x xp xb
  let y (i : ι) := withAxes F.axes (v i) x
  have yin (i : ι) : y i ∈ convexHull ℝ S := by
    let T (j : Fin d) : Set ℝ := if j ∈ F.axes then {v i j} else {lo j, hi j}
    apply box_hull (R:=T)
    · intro b hb'
      apply cover i b
      · intro j
        by_cases hj : j ∈ F.axes
        · have eq : b j = v i j := by simpa [T,hj] using hb' j
          rw [eq]; exact vg _ _
        · have hr : b j = lo j ∨ b j = hi j := by simpa [T,hj] using hb' j
          rcases hr with h|h <;> rw [h]; exacts [lg _, hg _]
      · intro j hj
        simpa [T,hj] using hb' j
    · intro j
      by_cases hj : j ∈ F.axes
      · simp [T,y,hj]
      · have bounds := xb j hj
        simpa [T,y,hj,convexHull_pair,segment_eq_Icc ((lm j).trans (mh j)).le] using
          (show x j ∈ Icc (lo j) (hi j) from ⟨bounds.1.le,bounds.2.le⟩)
  have hm := (convex_convexHull ℝ S).sum_mem (t:=Finset.univ)
    (fun i _ => (xp i).le) (F.mass x) (fun i _ => yin i)
  convert hm using 1
  ext j
  have mapped := map_sum (evCoord j) (fun i => F.weights x i • y i) univ
  simp only [evCoord_apply, map_smul, smul_eq_mul] at mapped
  by_cases hj : j ∈ F.axes
  · rw [mapped]
    simp [y,hj,F.reconstruct x j hj]
  · rw [mapped]
    simp [y,hj,← Finset.sum_mul,F.mass]

end
end ChartHole
