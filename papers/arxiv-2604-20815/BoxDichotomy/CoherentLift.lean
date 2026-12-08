import BoxDichotomy.PlanarScale

namespace BoxDichotomy
open Finset
open scoped Classical
noncomputable section
namespace Grid

private structure Interval where
  lo : ℝ
  hi : ℝ
  valid : lo≤hi

private def Interval.Has (s : Interval) (x : ℝ) := s.lo≤x ∧ x≤s.hi

private def unitSegment (wide : Prop) : Interval :=
  ⟨0,if wide then 1 else 0,by split <;> norm_num⟩

private def thickened (p : ℕ) (wide : Prop) : Interval :=
  ⟨2*p,2*p+if wide then 1/2 else 0,by split <;> linarith⟩

private def closed (lo hi : ℕ) (proper : lo<hi) : Interval :=
  ⟨2*lo,2*hi-1,by
    have h : (lo:ℝ)+1≤hi := by exact_mod_cast proper
    linarith⟩

private def span (n : ℕ) : Interval := ⟨0,2*n+1,by positivity⟩

private theorem thick_hit {x : ℝ} {p lo hi : ℕ} {wide : Prop} {proper : lo<hi}
    (left : (thickened p wide).Has x) (right : (closed lo hi proper).Has x) : lo≤p ∧ p<hi := by
  rcases left with ⟨left,top⟩
  rcases right with ⟨lower,upper⟩
  change 2*(p:ℝ)≤x at left
  change x≤2*(p:ℝ)+(if wide then 1/2 else 0) at top
  change 2*(lo:ℝ)≤x at lower
  change x≤2*(hi:ℝ)-1 at upper
  constructor
  · by_contra! bad
    have aux : (p:ℝ)+1≤lo := by exact_mod_cast bad
    split at top <;> linarith
  · exact_mod_cast (show (p:ℝ)<hi by linarith)

private theorem point_thick (p : ℕ) (wide : Prop) : (thickened p wide).Has (2*p) :=
  ⟨le_rfl,(thickened p wide).valid⟩

private theorem point_closed {p lo hi : ℕ} {prop : lo<hi} (hp : lo≤p ∧ p<hi) :
    (closed lo hi prop).Has (2*p) := by
  have low : (lo:ℝ)≤p := by exact_mod_cast hp.1
  have high : (p:ℝ)+1≤hi := by exact_mod_cast hp.2
  change 2*(lo:ℝ)≤2*p ∧ 2*(p:ℝ)≤2*hi-1
  constructor <;> linarith

variable {D P V : Type*} [Fintype D] [Fintype V]
private def cap (G : Grid V V) : ℕ := univ.sup fun v=>max (G.point v false) (G.point v true)

private theorem point_cap (G : Grid V V) (v : V) (z : Bool) : G.point v z≤cap G := by
  have h := Finset.le_sup (f:=fun x=>max (G.point x false) (G.point x true)) (mem_univ v)
  change _ ≤ cap G at h
  cases z <;> exact (by first | exact (le_max_left ..).trans h | exact (le_max_right ..).trans h)

private def axis (a b j : D) : Option Bool := if j=a then some false else if j=b then some true else none

private def coordinate (G : Grid V V) (k l i : P) (v : V) (wide : Prop) : Option Bool → Interval
  | none => unitSegment wide
  | some z => if i=k then thickened (G.point v z) wide
      else if i=l then closed (G.start v z) (G.stop v z) (G.proper v z) else span (cap G)

/-- Thicken the distinguished point family in precisely its requested directions,
extend the planar rectangles, and put large boxes in every other family. -/
def family (G : Grid V V) (k l : P) (a b : D) (F : P→Finset D) : Family D (fun _ : P=>V) :=
  fun i v=>let s := fun j=>coordinate G k l i v (j∈F i) (axis a b j)
           ⟨fun j=>(s j).lo,fun j=>(s j).hi,fun j=>(s j).valid⟩

theorem family_directions (G : Grid V V) (k l : P) (a b : D) (F : P→Finset D)
    (dirs : ∀i,i≠k → a∈F i ∧ b∈F i) : HasDirections (G.family k l a b F) F := by
  intro i v
  ext j
  rw [Box.mem_directions]
  change (coordinate G k l i v (j∈F i) (axis a b j)).lo <
    (coordinate G k l i v (j∈F i) (axis a b j)).hi ↔ _
  cases hz : axis a b j with
  | none => simp [coordinate,unitSegment]; split <;> simp_all
  | some z =>
    by_cases left : i=k
    · simp [coordinate,left,thickened]; split <;> simp_all
    · have active : j∈F i := by
        unfold axis at hz
        split at hz
        · next h => exact h ▸ (dirs i left).1
        · split at hz
          · next h => exact h ▸ (dirs i left).2
          · contradiction
      simp only [active,iff_true,coordinate,if_neg left]
      split
      · have prop : (G.start v z:ℝ)+1≤G.stop v z := by exact_mod_cast G.proper v z
        change 2*(G.start v z:ℝ)<2*(G.stop v z:ℝ)-1
        linarith
      · change 0<2*(cap G:ℝ)+1
        positivity

omit [Fintype D] in
theorem family_edge (G : Grid V V) {k l : P} (kl : k≠l) {a b : D} (ab : a≠b) (F : P→Finset D)
    (v : P→V) : Edge (G.family k l a b F) v ↔ G.Hit (v k) (v l) := by
  constructor
  · rintro ⟨x,all⟩
    have test (j : D) (z : Bool) (eq : axis a b j=some z) :
        G.start (v l) z≤G.point (v k) z ∧ G.point (v k) z<G.stop (v l) z := by
      apply thick_hit (x:=x j) (wide:=j∈F k) (proper:=G.proper ..)
      · have box := all k j
        change (coordinate G k l k (v k) (j∈F k) (axis a b j)).Has (x j) at box
        simpa [eq,coordinate] using box
      · have box := all l j
        change (coordinate G k l l (v l) (j∈F l) (axis a b j)).Has (x j) at box
        simpa [eq,coordinate,kl.symm] using box
    intro z
    cases z
    · exact test a false (by simp [axis])
    · exact test b true (by simp [axis,ab.symm])
  · intro hit
    let x (j : D) : ℝ := match axis a b j with
      | none => 0
      | some z => 2*G.point (v k) z
    refine ⟨x,fun i j=>?_⟩
    change (coordinate G k l i (v i) (j∈F i) (axis a b j)).Has (x j)
    cases hz : axis a b j with
    | none =>
      simp only [x,hz,coordinate]
      exact ⟨le_rfl,(unitSegment _).valid⟩
    | some z =>
      simp only [x,hz,coordinate]
      split
      · next eq => subst i; exact point_thick ..
      · split
        · next eq => subst i; exact point_closed (hit z)
        · have bound : (G.point (v k) z:ℝ)≤cap G := by exact_mod_cast point_cap G (v k) z
          change 0≤2*(G.point (v k) z:ℝ) ∧ 2*(G.point (v k) z:ℝ)≤2*cap G+1
          constructor
          · positivity
          · linarith

end Grid
end
end BoxDichotomy
