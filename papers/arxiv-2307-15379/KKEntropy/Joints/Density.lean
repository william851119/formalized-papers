import KKEntropy.Joints.Configuration
import CliquePowers.Parameter

namespace KKEntropy.Joints
open CliquePowers Real Finset
noncomputable section

/-- The ratio of the two consecutive real binomial coefficients in the
sharp line bound. -/
theorem choose_ratio {d : ℕ} {x : ℝ} (hd : 0<d) (hx : (d:ℝ)≤x) :
    realChoose x (d-1) = (d:ℝ)*realChoose x d/(x-d+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [Nat.add_one_sub_one,realChoose,realChoose,falling_succ,Nat.factorial_succ]
  push_cast at *
  have pos : 0<x-k := by linarith
  have fk : (k.factorial:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have kpos : (k:ℝ)+1≠0 := by positivity
  rw [show x-((k:ℝ)+1)+1=x-k by ring]
  field_simp

/-- The conclusion for a critical configuration follows from the volume
estimate J ≥ binom(dJ/L+d−1,d) obtained with equalized average parameters. -/
theorem critical_line_bound {d J L : ℕ} {x : ℝ} (hd : 0<d) (hp : 0<J) (hl : 0<L)
    (hx : (d:ℝ)≤x) (card : (J:ℝ)=realChoose x d)
    (volume : realChoose ((d:ℝ)*J/L+d-1) d≤J) : realChoose x (d-1)≤L := by
  have dj : (0:ℝ)<d := Nat.cast_pos.mpr hd
  have jp : (0:ℝ)<J := Nat.cast_pos.mpr hp
  have lp : (0:ℝ)<L := Nat.cast_pos.mpr hl
  have frac : 0<(d:ℝ)*J/L := div_pos (mul_pos dj jp) lp
  have h : (d:ℝ)*J/L+d-1 ≤ x := by
    by_contra! inv
    have lt := realChoose_strictMono d hd (show (x:ℝ)∈Set.Ioi ((d:ℝ)-1) by
      change (d:ℝ)-1<x; linarith) (show (d:ℝ)*J/L+d-1∈Set.Ioi ((d:ℝ)-1) by
      change (d:ℝ)-1<_; linarith) inv
    linarith only [volume,lt,card]
  rw [choose_ratio hd hx,←card,div_le_iff₀ (by linarith : 0<x-d+1)]
  have ratio : (d:ℝ)*J/L ≤ x-d+1 := by linarith only [h]
  simpa only [mul_comm] using (div_le_iff₀ lp).mp ratio

/-- Pass from a denser critical subconfiguration to the whole configuration
in the proof of the sharp joints bound. -/
theorem lift_line_bound {d j l J L : ℕ} {x : ℝ} (hd : 0<d) (hj : 0<j) (hl : 0<l)
    (hjJ : j≤J) (hL : 0<L) (hx : (d:ℝ)≤x) (card : (J:ℝ)=realChoose x d)
    (denser : (J:ℝ)/L ≤ (j:ℝ)/l)
    (small : ∀ y : ℝ, (d:ℝ)≤y → (j:ℝ)=realChoose y d → realChoose y (d-1)≤l) :
    realChoose x (d-1)≤L := by
  have pos : (0:ℝ)<l := Nat.cast_pos.mpr hl
  have posL : (0:ℝ)<L := Nat.cast_pos.mpr hL
  obtain ⟨y,hy,hcount⟩ := link_interpolation (k:=d) (h:=d) hd le_rfl
    (show d.choose d≤j by rw [Nat.choose_self]; omega)
  have le : y≤x := by
    by_contra! gt
    have h := realChoose_strictMono d hd (show x∈Set.Ioi ((d:ℝ)-1) by change _<x; linarith)
      (show y∈Set.Ioi ((d:ℝ)-1) by change _<y; linarith) gt
    change realChoose x d<realChoose y d at h
    rw [←card,hcount] at h
    exact (not_lt_of_ge (Nat.cast_le.mpr hjJ)) h
  have first := small y hy hcount.symm
  rw [choose_ratio hd hy,hcount,div_le_iff₀ (by linarith : 0<y-d+1)] at first
  have ds : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have mid : (d:ℝ)*((J:ℝ)/L) ≤ x-d+1 := calc
    _ ≤ d*((j:ℝ)/l) := mul_le_mul_of_nonneg_left denser ds.le
    _ ≤ y-d+1 := by rw [←mul_div_assoc,div_le_iff₀ pos]; linarith only [first,mul_comm (l:ℝ) (y-d+1)]
    _ ≤ _ := by linarith
  rw [choose_ratio hd hx,←card,div_le_iff₀ (by linarith : 0<x-d+1)]
  rw [←mul_div_assoc,div_le_iff₀ posL] at mid
  simpa only [mul_comm] using mid

end
end KKEntropy.Joints
