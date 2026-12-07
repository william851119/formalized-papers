import ConvexHoles.HeightSchedule

namespace ChartHole

open ConvexHoles Set Filter
open scoped Classical Topology
noncomputable section

variable {d : ℕ}

/-- In the second part of Lemma 7, an interior witness strictly clears the
test height. Its horizontal coordinates remain those of the test point. -/
theorem goodHeight_strict_lift {Q A B : Finset (Space (d+1))} {t H : ℝ}
    (height : GoodHeight Q Q (axis d) t) (ha : A ⊆ Q) (hb : B ⊆ Q)
    (bn : B.Nonempty) (p : Space d) (hp : appendHeight p H ∈ Q)
    (inside : p ∈ convInterior (dropHeight d '' ((A : Set _) ∪ (B : Set _)))) :
    ∃ z : ℝ, H < z ∧ appendHeight p z ∈ convexHull ℝ
      ((A : Set _) ∪ translate (B : Set _) (t • axis d)) := by
  have pr := (dropHeight_project true ((A : Set _) ∪ (B : Set _)) (appendHeight p H)).mp
    (by simpa using inside)
  have lift := (height A ha B hb bn (appendHeight p H) hp).2 pr
  let C := convexHull ℝ ((A : Set _) ∪ translate (B : Set _) (t • axis d))
  have lim : Tendsto (fun s : ℝ => appendHeight p H + s • axis d) (𝓝[>] 0)
      (𝓝 (appendHeight p H)) := by
    have ct : Continuous (fun s : ℝ => appendHeight p H + s • axis d) := by fun_prop
    simpa using ct.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0) (a:=0))
  have ev := lim.eventually (mem_interior_iff_mem_nhds.mp lift)
  have pos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, w⟩ := (pos.and ev).exists
  obtain ⟨y, hy, a, ha', eq⟩ := w
  have yeq : y = appendHeight p (H + (s + a)) := by
    rw [appendHeight_add_axis, add_smul]
    rw [smul_neg] at eq
    calc y = (appendHeight p H + s • axis d) + a • axis d := by rw [eq]; abel
         _ = _ := add_assoc ..
  exact ⟨H + (s + a), by linarith, yeq ▸ hy⟩

end
end ChartHole
