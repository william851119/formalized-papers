import EmptyBoxes.Maximum
import Mathlib.Topology.Semicontinuity.Basic

namespace EmptyBoxes
open Set Finset Filter Topology
noncomputable section

private abbrev Config (d n : ℕ) := Fin n → Fin d → Set.Icc (0:ℝ) 1
private def pointsOf {n d : ℕ} (X : Config d n) : Finset (Point d) :=
  univ.image (fun j i => (X j i : ℝ))

private theorem shrink_open {d : ℕ} (b : Box d) (unit : b.InUnit) {a : ℝ} (lt : a<b.vol) :
    ∃ w : Box d, w.InUnit ∧ a<w.vol ∧ ∀ i, b.lo i<w.lo i ∧ w.hi i<b.hi i := by
  let w (t : ℝ) : Box d := ⟨fun i => b.lo i+t,fun i => b.hi i-t⟩
  have e : (w 0).vol=b.vol := by simp [w,Box.vol]
  have cont : Continuous (fun t => (w t).vol) := by unfold Box.vol; dsimp [w]; fun_prop
  have vol : ∀ᶠ t in 𝓝[>] (0:ℝ), a<(w t).vol :=
    (cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt (e ▸ lt)
  have side (i : Fin d) : ∀ᶠ t in 𝓝[>] (0:ℝ), t<(b.hi i-b.lo i)/2 :=
    (eventually_lt_nhds (by linarith [(unit i).2.1] : (0:ℝ)<(b.hi i-b.lo i)/2)).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  obtain ⟨t,ht,side,hv⟩ := (pos.and ((eventually_all.mpr side).and vol)).exists
  change 0<t at ht
  refine ⟨w t,?_,hv,?_⟩
  · intro i
    change 0≤b.lo i+t ∧ b.lo i+t<b.hi i-t ∧ b.hi i-t≤1
    exact ⟨by linarith [(unit i).1],by linarith [side i],by linarith [(unit i).2.2]⟩
  · intro i
    exact ⟨lt_add_of_pos_right _ ht,sub_lt_self _ ht⟩

private theorem lowerSemicontinuous_dispersion (d n : ℕ) (hd : 0<d) :
    LowerSemicontinuous (fun X : Config d n => dispersion (pointsOf X)) := by
  intro X a lt
  obtain ⟨b,unit,empty,volume⟩ := dispersion_attained hd (pointsOf X)
  obtain ⟨w,good,vol,interior⟩ := shrink_open b unit (a:=a) (by simpa [volume] using lt)
  have nb (j : Fin n) : ∀ᶠ Y in 𝓝 X, ¬w.Contains (fun i => (Y j i : ℝ)) := by
    have outside := empty _ (mem_image_of_mem (fun j i => (X j i : ℝ)) (mem_univ j))
    change ¬∀ i, b.lo i < (X j i : ℝ) ∧ (X j i : ℝ) < b.hi i at outside
    obtain ⟨i,ex⟩ := not_forall.mp outside
    have ct : Continuous (fun Y : Config d n => (Y j i : ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply i).comp (continuous_apply j))
    by_cases lo : b.lo i < (X j i : ℝ)
    · have high : b.hi i≤(X j i : ℝ) := le_of_not_gt (fun e => ex ⟨lo,e⟩)
      filter_upwards [ct.continuousAt.tendsto.eventually_const_lt ((interior i).2.trans_le high)] with Y h inside
      exact (inside i).2.not_gt h
    · filter_upwards [ct.continuousAt.tendsto.eventually_lt_const ((le_of_not_gt lo).trans_lt (interior i).1)] with Y h inside
      exact (inside i).1.not_gt h
  filter_upwards [eventually_all.mpr nb] with Y hY
  apply vol.trans_le (volume_le_dispersion good ?_)
  intro x hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact hY j

/-- The infimum defining optimal dispersion is realized by an exactly
`n`-point set. Repeated points in a minimizing tuple are padded with new
points, which can only decrease its dispersion. -/
theorem minDispersion_attained {d : ℕ} (hd : 0<d) (n : ℕ) :
    ∃ P : Finset (Point d), P.card=n ∧ (∀ x∈P,inCube x) ∧ dispersion P=minDispersion d n := by
  classical
  letI : Nonempty (Config d n) := ⟨fun _ _ => ⟨0,by norm_num⟩⟩
  obtain ⟨X,_,minimal⟩ := LowerSemicontinuousOn.exists_isMinOn Set.univ_nonempty isCompact_univ
    ((lowerSemicontinuous_dispersion d n hd).lowerSemicontinuousOn Set.univ)
  have size : (pointsOf X).card≤n := card_image_le.trans (by simp)
  have unit : ∀ x∈pointsOf X,inCube x := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact fun i => (X j i).2
  obtain ⟨P,sub,sz,pu⟩ := pad_points hd (pointsOf X) unit (n-(pointsOf X).card)
  have sz' : P.card=n := by omega
  refine ⟨P,sz',pu,le_antisymm ?_ (minDispersion_le_set P sz' pu)⟩
  have drop : dispersion P≤dispersion (pointsOf X) := by
    apply dispersion_le (dispersion_nonneg _)
    intro b u empty
    exact volume_le_dispersion u (fun x hx => empty x (sub hx))
  apply drop.trans
  apply le_minDispersion hd
  intro Q qsize qunit
  let e : Fin n ≃ Q := (Finset.equivFinOfCardEq qsize).symm
  let Y : Config d n := fun j i => ⟨(e j).val i, qunit _ (e j).property i⟩
  have cover : pointsOf Y=Q := by
    ext x
    constructor
    · intro h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact (e j).property
    · intro h
      obtain ⟨j,hj⟩ := e.surjective ⟨x,h⟩
      exact mem_image.mpr ⟨j,mem_univ _,congrArg Subtype.val hj⟩
  simpa only [cover] using isMinOn_iff.mp minimal Y (Set.mem_univ Y)

end
end EmptyBoxes
