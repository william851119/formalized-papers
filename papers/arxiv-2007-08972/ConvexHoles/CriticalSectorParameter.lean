import ConvexHoles.ReflexCoordinates

namespace ConvexHoles.CriticalSector
open Set
open scoped Classical
noncomputable section

/-- Three sides of the unit diamond, swept clockwise from the first outer ray
to the second. The omitted fourth side is the empty sector of Lemma 19. -/
def dx (t : ℝ) := if t ≤ 2 then 1 - t else t - 3
def dy (t : ℝ) := if t ≤ 1 then -t else t - 2

def cross (s t : ℝ) := dx s * dy t - dy s * dx t

private theorem adjacent_pos {s t : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) (different : s ≠ 1 ∨ t ≠ 0)
    (short : s ≠ 0 ∨ t ≠ 1) : 0 < (1-s)*(1-t)+s*t := by
  have a := mul_nonneg (sub_nonneg.mpr s1) (sub_nonneg.mpr t1)
  have b := mul_nonneg s0 t0
  by_contra! bad
  obtain cs|ct := mul_eq_zero.mp (show (1-s)*(1-t)=0 by linarith)
  · obtain zs|zt := mul_eq_zero.mp (show s*t=0 by linarith)
    · linarith
    · exact different.elim (fun h=>h (by linarith)) (fun h=>h zt)
  · obtain zs|zt := mul_eq_zero.mp (show s*t=0 by linarith)
    · exact short.elim (fun h=>h zs) (fun h=>h (by linarith))
    · linarith

/-- Two rays in increasing order bound a clockwise convex sector precisely
when the parameter difference is less than a half turn. -/
theorem cross_neg {s t : ℝ} (hs : 0≤s) (ht : t≤3) (st : s<t) (short : t<s+2) :
    cross s t<0 := by
  by_cases s1 : s≤1
  · have s2 : s≤2 := by linarith
    by_cases t1 : t≤1
    · simp only [cross,dx,dy,if_pos s1,if_pos s2,if_pos t1,if_pos (show t≤2 by linarith)]
      nlinarith
    by_cases t2 : t≤2
    · have pos := adjacent_pos (s:=s) (t:=t-1) hs s1 (by linarith) (by linarith)
          (.inr (by linarith)) (by by_contra! h; linarith)
      simp only [cross,dx,dy,if_pos s1,if_pos s2,if_neg t1,if_pos t2]
      nlinarith
    · simp only [cross,dx,dy,if_pos s1,if_pos s2,if_neg t1,if_neg t2]
      nlinarith
  · have t1 : ¬t≤1 := by linarith
    by_cases t2 : t≤2
    · simp only [cross,dx,dy,if_neg s1,if_pos (show s≤2 by linarith),if_neg t1,if_pos t2]
      nlinarith
    by_cases s2 : s≤2
    · have pos := adjacent_pos (s:=s-1) (t:=t-2) (by linarith) (by linarith) (by linarith) (by linarith)
          (.inr (by linarith)) (.inl (by linarith))
      simp only [cross,dx,dy,if_neg s1,if_pos s2,if_neg t1,if_neg t2]
      nlinarith
    · simp only [cross,dx,dy,if_neg s1,if_neg s2,if_neg t1,if_neg t2]
      nlinarith

theorem cross_self (s : ℝ) : cross s s=0 := by unfold cross; ring
theorem cross_swap (s t : ℝ) : cross s t= -cross t s := by unfold cross; ring

theorem cross_long {s t : ℝ} (hs : 0≤s) (ht : t≤3) (long : s+2≤t) : cross s t=t-s-2 := by
  have s1 : s≤1 := by linarith
  have t1 : ¬t≤1 := by linarith
  by_cases t2 : t≤2
  · have a : s=0 := by linarith
    have b : t=2 := by linarith
    norm_num [a,b,cross,dx,dy]
  · simp only [cross,dx,dy,if_pos s1,if_pos (show s≤2 by linarith),if_neg t1,if_neg t2]
    ring

/-- A convex window cuts out exactly an interval of the three-sided chart. -/
theorem cross_interval {s t p : ℝ} (hs : 0≤s) (ht : t≤3) (st : s<t) (short : t<s+2)
    (hp : 0≤p) (hp' : p≤3) :
    cross s p≤0 ∧ cross p t≤0 ↔ s≤p ∧ p≤t := by
  constructor
  · rintro ⟨a,b⟩
    constructor
    · by_contra! before
      by_cases h : s<p+2
      · have n := cross_neg hp (show s≤3 by linarith) before h
        rw [cross_swap] at a
        linarith
      · rw [cross_long hp ht (by linarith)] at b
        linarith
    · by_contra! after
      by_cases h : p<t+2
      · have n := cross_neg (show 0≤t by linarith) hp' after h
        rw [cross_swap] at b
        linarith
      · rw [cross_long hs hp' (by linarith)] at a
        linarith
  · rintro ⟨a,b⟩
    constructor
    · rcases a.eq_or_lt with rfl|k
      · rw [cross_self]
      · exact (cross_neg hs hp' k (by linarith)).le
    · rcases b.eq_or_lt with rfl|k
      · rw [cross_self]
      · exact (cross_neg hp ht k (by linarith)).le

/-- Every nonzero direction outside the open outer sector has a common
positive scaling of its two coordinates in the chart. -/
theorem ray_parameter {x y : ℝ} (nz : x≠0 ∨ y≠0) (outside : x≤0 ∨ y≤0) :
    ∃ t ∈ Icc (0:ℝ) 3, ∃ r>0, x=r*dx t ∧ y=r*dy t := by
  by_cases xp : 0≤x
  · by_cases yp : 0<y
    · have z : x=0 := by rcases outside with h|h <;> linarith
      exact ⟨3,by constructor <;> norm_num,y,yp,by norm_num [dx,z],by norm_num [dy]⟩
    have r : 0<x-y := by rcases nz with h|h <;> by_contra! q <;> apply h <;> linarith
    let t := -y/(x-y)
    have t0 : 0≤t := div_nonneg (by linarith) r.le
    have t1 : t≤1 := (div_le_one r).mpr (by linarith)
    have eq : t*(x-y)= -y := div_mul_cancel₀ _ r.ne'
    refine ⟨t,⟨t0,by linarith⟩,x-y,r,?_,?_⟩ <;> simp only [dx,dy,if_pos t1,if_pos (show t≤2 by linarith)] <;> nlinarith
  · by_cases yp : y≤0
    · have r : 0< -x-y := by linarith
      let t := 1 + (-x)/(-x-y)
      have lo : 1<t := lt_add_of_pos_right _ (div_pos (by linarith) r)
      have hi : t≤2 := by have := (div_le_one r).mpr (show -x≤ -x-y by linarith); dsimp [t]; linarith
      have eq : (t-1)*(-x-y)= -x := by dsimp [t]; rw [add_sub_cancel_left,div_mul_cancel₀ _ r.ne']
      refine ⟨t,⟨by linarith,by linarith⟩,-x-y,r,?_,?_⟩ <;> simp only [dx,dy,if_pos hi,if_neg lo.not_ge] <;> nlinarith
    · have r : 0<y-x := by linarith
      let t := 2+y/(y-x)
      have lo : 2<t := lt_add_of_pos_right _ (div_pos (by linarith) r)
      have hi : t≤3 := by have := (div_le_one r).mpr (show y≤y-x by linarith); dsimp [t]; linarith
      have eq : (t-2)*(y-x)=y := by dsimp [t]; rw [add_sub_cancel_left,div_mul_cancel₀ _ r.ne']
      refine ⟨t,⟨by linarith,hi⟩,y-x,r,?_,?_⟩ <;> simp only [dx,dy,if_neg lo.not_ge,if_neg (show ¬t≤1 by linarith)] <;> nlinarith

end
end ConvexHoles.CriticalSector
