import ConvexHoles.ChartHole.ScaleMinimum
import ConvexHoles.ChartHole.Scale

namespace ChartHole
open ConvexHoles Finset Set
open scoped Classical
noncomputable section

/-- A point of the lower band in the mixed convex hull belongs to the
upward prism over the actual selected lower vertices. -/
theorem lower_band_prism {d : ℕ} (R : Fin d → Finset ℝ)
    (three : ∀ j, ∃ a ∈ R j, ∃ b ∈ R j, ∃ c ∈ R j, a < b ∧ b < c)
    {Q : Finset (Space (d+1))} {t H : ℝ} (ok : GoodHeight Q Q (axis d) t)
    (grid : ∀ x : Space d, (∀ j, x j ∈ R j) → appendHeight x 0 ∈ Q ∧ appendHeight x H ∈ Q)
    (c : ℝ) (_ht : 0 ≤ t) (L V : Finset (Space (d+1)))
    (vg : ∀ x ∈ L ∪ V, ∀ j : Fin d, x j.castSucc ∈ R j)
    (lo : ∀ x ∈ L, c ≤ x (Fin.last d)) (hi : ∀ x ∈ V, c+t ≤ x (Fin.last d))
    (u : Space (d+1)) (ug : ∀ j : Fin d, u j.castSucc ∈ R j) (uh : u (Fin.last d) ≤ c+H)
    (inside : u ∈ convexHull ℝ ((L : Set _) ∪ (V : Set _))) :
    u ∈ above (axis d) (convexHull ℝ (L : Set _)) := by
  classical
  let S := L ∪ V
  have ins : u ∈ convexHull ℝ (S : Set _) := by simpa [S] using inside
  rw [Finset.convexHull_eq] at ins
  obtain ⟨f, fn, fs, fe⟩ := ins
  rw [centerMass_eq_of_sum_1 _ _ fs] at fe
  change (∑ i ∈ S, f i • i) = u at fe
  let D := dropHeight d
  let z := evCoord (Fin.last d)
  obtain ⟨a, asub, w, wp, ind, ws, wv, wc⟩ := minimum_support S D z f fn
  have mass : ∑ i : a, w i = 1 := by simpa [sum_attach] using ws.trans fs
  have proj : ∑ i : a, w i • D i = D u := by
    rw [← fe, map_sum]
    simpa only [map_smul, Finset.attach_eq_univ] using (a.sum_attach (fun i => w i • D i)).trans wv
  have cost : ∑ i : a, w i * z i ≤ z u := by
    rw [← fe, map_sum]
    simpa only [map_smul, smul_eq_mul, Finset.attach_eq_univ] using
      (a.sum_attach (fun i => w i * z i)).trans_le wc
  let B := Finset.univ.filter (fun i : a => i.val ∉ L)
  have allLow (i : a) : i.val ∈ L := by
    by_contra hiL
    have hit : B.Nonempty := ⟨i, mem_filter.mpr ⟨Finset.mem_univ _, hiL⟩⟩
    have gap := simplex_scale R three ok grid (fun j : a => D j)
      (fun j => vg _ (asub j.property)) ind (fun j => w j) (fun j => wp _ j.property)
      mass (D u) ug proj B hit
    have le : (∑ j : a, w j * (c + (if j ∈ B then t else 0))) ≤ ∑ j : a, w j * z j := by
      apply sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (wp _ j.property).le
      by_cases jb : j ∈ B
      · rw [if_pos jb]
        have jl := (mem_filter.mp jb).2
        exact hi _ ((Finset.mem_union.mp (asub j.property)).resolve_left jl)
      · rw [if_neg jb, add_zero]
        have jl : j.val ∈ L := by simpa [B] using jb
        exact lo _ jl
    have sumcost : (∑ j : a, w j * (c + (if j ∈ B then t else 0))) =
        c + (∑ j ∈ B, w j) * t := by
      simp only [mul_add, mul_ite, mul_zero, sum_add_distrib, ← sum_mul, mass, one_mul,
        sum_ite_mem, Finset.univ_inter]
    rw [sumcost] at le
    change _ ≤ u (Fin.last d) at cost
    linarith
  let y := ∑ j : a, w j • j.val
  have yin : y ∈ convexHull ℝ (L : Set _) := (convex_convexHull ℝ _).sum_mem
    (fun j _ => (wp _ j.property).le) mass (fun j _ => subset_convexHull _ _ (allLow j))
  have zy : z y = ∑ j : a, w j * z j := by simp [y]
  have dy : D y = D u := by simpa [y] using proj
  refine ⟨y, yin, z u - z y, by rw [zy]; linarith, ?_⟩
  ext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [z, axis]
  · have coord := congrArg (evCoord j) dy
    simpa [D, dropHeight, axis, Fin.castSucc_ne_last] using coord.symm

end
end ChartHole
