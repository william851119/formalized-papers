import RedBlue.AngleSector

namespace RedBlue
open ConvexHoles Real Finset Set
open scoped Classical
noncomputable section

/-- The angular order of the non-apex points in a closed half-plane.
Every interval with endpoints among its points cuts out a convex sector. -/
structure AngularWindow (S : Finset Point) (c : Point) where
  rays : Finset Point
  sub : rays ⊆ S.erase c
  angle : Point → ℝ
  inj : Set.InjOn angle (rays : Set Point)
  sector : ℝ → ℝ → Set Point
  convex : ∀ l h, Convex ℝ (sector l h)
  trace : ∀ l ∈ rays.image angle, ∀ h ∈ rays.image angle, l < h →
    ∀ x ∈ S, x ∈ sector l h ↔ x=c ∨ (x∈rays ∧ l ≤ angle x ∧ angle x ≤ h)

/-- Sweep the same half-plane from the other boundary. -/
def AngularWindow.reverse {S c} (W : AngularWindow S c) : AngularWindow S c where
  rays := W.rays
  sub := W.sub
  angle := fun x => - W.angle x
  inj := fun x hx y hy eq => W.inj hx hy (neg_inj.mp eq)
  sector := fun l h => W.sector (-h) (-l)
  convex := fun l h => W.convex (-h) (-l)
  trace := by
    intro l hl h hh lh x xs
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hl
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hh
    simp only [neg_neg,neg_lt_neg_iff] at *
    rw [W.trace _ (mem_image_of_mem _ hv) _ (mem_image_of_mem _ hu) lh x xs]
    simp only [neg_le_neg_iff]
    tauto

/-- The cut uses the upper semicircle of a full turn. The two endpoints
of a diameter cannot both occur among non-apex points in general position. -/
def windowOfCut (S : Finset Point) (c : Point) (gp : GeneralPosition S) (hc : c∈S)
    (t : ℝ) (tl : -π≤t) (th : t≤π) : AngularWindow S c := by
  let f := cutAngle t c
  let U := (S.erase c).filter (fun x => t+π ≤ f x)
  refine {
    rays := U, sub := filter_subset .., angle := f
    inj := (cutAngle_injOn gp hc t).mono (by exact_mod_cast (filter_subset .. : U ⊆ S.erase c))
    sector := angleSector c, convex := angleSector_convex c, trace := ?_ }
  intro l hl h hh lh x xs
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hl
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hh
  have um := mem_filter.mp hu
  have vm := mem_filter.mp hv
  have ux := mem_erase.mp um.1
  have vx := mem_erase.mp vm.1
  have ut := cutAngle_bounds tl th c u
  have vt := cutAngle_bounds tl th c v
  have low : t+π ≤ f u := um.2
  have high : f v ≤ t+2*π := vt.2
  have short : f v < f u + π := by
    have le : f v ≤ f u + π := by linarith
    refine le.lt_of_ne ?_
    intro eq
    have diff : f v - f u = π := by linarith
    have ne : u≠v := fun e => lh.ne (congrArg f e)
    apply orientation_nonzero gp hc ux.2 vx.2 ux.1.symm vx.1.symm ne
    rw [det_cutAngle t]
    change _ * sin (f v - f u) = 0
    rw [diff,sin_pi,mul_zero]
  by_cases eq : x=c
  · subst x
    simp [apex_mem_angleSector]
  rw [mem_angleSector_iff eq tl th ut.1 high lh short]
  change (f u ≤ f x ∧ f x ≤ f v) ↔ _
  exact ⟨fun b => Or.inr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨eq,xs⟩,low.trans b.1⟩,b⟩,
    fun b => (b.resolve_left eq).2⟩

end
end RedBlue
