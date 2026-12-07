import RedBlue.HortonGeometry

namespace RedBlue
open ConvexHoles Filter Real
open scoped Classical
noncomputable section

def raisePoint (t : ℝ) (p : Point) : Point := WithLp.toLp 2 ![p 0, p 1+t]

@[simp] theorem raisePoint_x (t : ℝ) (p : Point) : raisePoint t p 0=p 0 := rfl
@[simp] theorem raisePoint_y (t : ℝ) (p : Point) : raisePoint t p 1=p 1+t := rfl

@[simp] theorem raisePoint_orientation (t : ℝ) (a b c : Point) :
    planarOrientation (raisePoint t a) (raisePoint t b) (raisePoint t c) = planarOrientation a b c := by
  simp only [planarOrientation,raisePoint_x,raisePoint_y]
  ring

theorem raisePoint_horton {n : ℕ} {H : Fin n → Point} (h : PlanarHorton H) (t : ℝ) :
    PlanarHorton (raisePoint t ∘ H) := by
  induction h with
  | small H size ordered => exact PlanarHorton.small _ size ordered
  | split H size ordered e o sep ie io =>
    apply PlanarHorton.split (raisePoint t ∘ H) size ordered ie io
    rcases sep with h|h
    · left
      exact ⟨fun i j ij k => by simpa [Function.comp_def] using h.1 i j ij k,
        fun i j ij k => by simpa [Function.comp_def] using h.2 i j ij k⟩
    · right
      exact ⟨fun i j ij k => by simpa [Function.comp_def] using h.1 i j ij k,
        fun i j ij k => by simpa [Function.comp_def] using h.2 i j ij k⟩

private theorem eventually_above (b m : ℝ) (hm : 0<m) : ∀ᶠ t : ℝ in atTop, 0 < b+m*t := by
  apply (eventually_gt_atTop (-b/m)).mono
  intro t ht
  have h := (div_lt_iff₀ hm).mp ht
  linarith [mul_comm m t]

/-- Translating the upper child far enough makes each of its points lie above
every lower secant, and every lower point below every upper secant. -/
theorem exists_raise_deepBelow {m n : ℕ} (X : Fin m → Point) (Y : Fin n → Point)
    (xm : StrictMono (fun i => X i 0)) (ym : StrictMono (fun j => Y j 0)) :
    ∃ t : ℝ, DeepBelow X (raisePoint t ∘ Y) := by
  have above : ∀ᶠ t : ℝ in atTop, ∀ i j : Fin m, ∀ k : Fin n,
      i<j → 0<planarOrientation (X i) (X j) (raisePoint t (Y k)) := by
    simp only [Filter.eventually_all]
    intro i j k h
    apply (eventually_above (planarOrientation (X i) (X j) (Y k)) (X j 0-X i 0) (sub_pos.mpr (xm h))).mono
    intro t ht
    change 0 < (X j 0-X i 0)*(Y k 1+t-X i 1) - (X j 1-X i 1)*(Y k 0-X i 0)
    unfold planarOrientation at ht
    linarith only [ht,show (X j 0-X i 0)*(Y k 1+t-X i 1) =
      (X j 0-X i 0)*(Y k 1-X i 1)+(X j 0-X i 0)*t by ring]
  have below : ∀ᶠ t : ℝ in atTop, ∀ i j : Fin n, ∀ k : Fin m,
      i<j → planarOrientation (raisePoint t (Y i)) (raisePoint t (Y j)) (X k) < 0 := by
    simp only [Filter.eventually_all]
    intro i j k h
    apply (eventually_above (-planarOrientation (Y i) (Y j) (X k)) (Y j 0-Y i 0) (sub_pos.mpr (ym h))).mono
    intro t ht
    change (Y j 0-Y i 0)*(X k 1-(Y i 1+t))-(Y j 1+t-(Y i 1+t))*(X k 0-Y i 0)<0
    unfold planarOrientation at ht
    linarith only [ht,show (Y j 0-Y i 0)*(X k 1-(Y i 1+t))-(Y j 1+t-(Y i 1+t))*(X k 0-Y i 0)=
      (Y j 0-Y i 0)*(X k 1-Y i 1)-(Y j 1-Y i 1)*(X k 0-Y i 0)-(Y j 0-Y i 0)*t by ring]
  obtain ⟨t,ht,lt⟩ := (above.and below).exists
  exact ⟨t,fun i j ij k => ht i j k ij,fun i j ij k => lt i j k ij⟩

end
end RedBlue
