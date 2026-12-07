import EmptyBoxes.Shrink
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Prime.Basic

namespace EmptyBoxes
noncomputable section

def gridShift (p r : ℕ) : ℝ := 2*r/((p:ℝ)*(p-1))

private theorem same_level {p d r t k a b : ℕ} (prime : p.Prime) (pd : 2*d+1<p)
    (p3 : 3≤p) (hr : r≤d) (ht : t≤d) {s u : ℝ}
    (width : u-s<2/(p:ℝ)^(k+2))
    (ar : s-gridShift p r≤(a:ℝ)/(p:ℝ)^(k+1))
    (ar' : (a:ℝ)/(p:ℝ)^(k+1)<u-gridShift p r)
    (bt : s-gridShift p t≤(b:ℝ)/(p:ℝ)^(k+1))
    (bt' : (b:ℝ)/(p:ℝ)^(k+1)<u-gridShift p t) : r=t := by
  let Z := ((a:ℤ)-b)*((p:ℤ)-1)+2*((r:ℤ)-t)*(p:ℤ)^k
  let D := (p:ℝ)^(k+1)*((p:ℝ)-1)
  have pr : (3:ℝ)≤p := by exact_mod_cast p3
  have pp : (0:ℝ)<p := by linarith
  have pm : 0<(p:ℝ)-1 := by linarith
  have dp : 0<D := mul_pos (pow_pos pp _) pm
  let x := (a:ℝ)/(p:ℝ)^(k+1)+gridShift p r
  let y := (b:ℝ)/(p:ℝ)^(k+1)+gridShift p t
  have mul : (Z:ℝ)=(x-y)*D := by
    dsimp [Z,x,y,D,gridShift]
    push_cast
    field_simp [pp.ne',pm.ne',pow_succ]
    ring
  have cap : (2/(p:ℝ)^(k+2))*D<2 := by
    dsimp [D]; rw [show k+2=(k+1)+1 by omega,pow_succ]
    field_simp
    nlinarith [pow_pos pp (k+1)]
  have xy : x-y<u-s := by dsimp [x,y]; linarith
  have yx : y-x<u-s := by dsimp [x,y]; linarith
  have upper : (Z:ℝ)<2 := mul ▸ (mul_lt_mul_of_pos_right (xy.trans width) dp).trans cap
  have lower : -(Z:ℝ)<2 := by
    rw [mul]
    linarith [(mul_lt_mul_of_pos_right (yx.trans width) dp).trans cap]
  have ub : Z<2 := by exact_mod_cast upper
  have lb : -Z<2 := by exact_mod_cast lower
  obtain ⟨v,hv⟩ := prime.odd_of_ne_two (by omega)
  have vcast : (p:ℤ)=2*(v:ℤ)+1 := by exact_mod_cast hv
  have even : Z=2*(((a:ℤ)-b)*v+((r:ℤ)-t)*(p:ℤ)^k) := by
    dsimp [Z]
    nth_rw 1 [vcast]
    ring
  have zero : Z=0 := by omega
  obtain ⟨c,hc⟩ := sub_one_dvd_pow_sub_one (p:ℤ) k
  have div : (p:ℤ)-1 ∣ 2*((r:ℤ)-t) := by
    refine ⟨-((a:ℤ)-b)-2*((r:ℤ)-t)*c,?_⟩
    dsimp [Z] at zero
    nlinarith only [zero,congrArg (fun z : ℤ => 2*((r:ℤ)-t)*z) hc]
  rcases le_total t r with le|le
  · have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) div
    omega
  · have negDiv := dvd_neg.mpr div
    have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) negDiv
    omega

/-- Claim 8. A witness on the coarser of two levels can be rewritten
on the finer grid. The two translated rational points at that level
are separated by at least twice the next mesh. -/
theorem claim8 {p d : ℕ} (prime : p.Prime) (pd : 2*d+1<p) (p3 : 3≤p)
    {s u : ℝ} {r t : ℕ} (hr : r≤d) (ht : t≤d)
    (br : BadInterval p (s-gridShift p r) (u-gridShift p r))
    (bt : BadInterval p (s-gridShift p t) (u-gridShift p t)) : r=t := by
  obtain ⟨k,a,ar,ar',wr⟩ := br
  obtain ⟨l,b,bt,bt',wt⟩ := bt
  have pp : (0:ℝ)<p := by exact_mod_cast prime.pos
  have liftGrid {i j : ℕ} (h : i≤j) (c : ℕ) :
      ((c*p^(j-i):ℕ):ℝ)/(p:ℝ)^(j+1)=(c:ℝ)/(p:ℝ)^(i+1) := by
    rw [show j+1=i+1+(j-i) by omega,pow_add]
    push_cast
    field_simp
  rcases le_total k l with h|h
  · have eq := liftGrid h a
    rw [←eq] at ar ar'
    exact same_level prime pd p3 hr ht (by linarith : u-s<2/(p:ℝ)^(l+2)) ar ar' bt bt'
  · have eq := liftGrid h b
    rw [←eq] at bt bt'
    exact same_level prime pd p3 hr ht (by linarith : u-s<2/(p:ℝ)^(k+2)) ar ar' bt bt'

/-- For d=3, the source's fourth prime is 7. The shifts at r=0 and
r=3 both have a level-one grid point in the indicated interval. -/
theorem claim8_seven_counterexample :
    BadInterval 7 (1/7-gridShift 7 0) (1/7+1/49-gridShift 7 0) ∧
    BadInterval 7 (1/7-gridShift 7 3) (1/7+1/49-gridShift 7 3) := by
  constructor
  · exact ⟨0,1,by norm_num [gridShift],by norm_num [gridShift],by norm_num [gridShift]⟩
  · exact ⟨0,0,by norm_num [gridShift],by norm_num [gridShift],by norm_num [gridShift]⟩

end
end EmptyBoxes
