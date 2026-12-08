import BrownErdosSos.PackingThinScaleParameters

namespace BrownErdosSos.Packing.Thin
open Finset
open scoped Classical
noncomputable section

/-- Simultaneous thinning parameters and the three deletion estimates retain
enough labeled seed copies, measured against the entire host t-layer. -/
theorem plentiful_after_pruning {Y : Type*} {a t k L C D n : ℕ} {δ η ρ J K E kept : ℝ}
    {A B F W : ℕ→ℝ} (s : ScaleAt a t k L C D n η ρ J A B) (pos : 0<η) (small : η≤1/8)
    (accuracy : 7*η≤δ) (rp : 0<ρ) (jp : 0≤J) (tp : 0<t) (regular : ρ*(n:ℝ)^a≤K)
    (blue : Finset Y) (R : Y→ℝ) (many : (1-η)*(n.choose t:ℝ)≤blue.card)
    (few : blue.card≤n.choose t) (root : ∀x∈blue,|R x-K|≤K/quarterRoot n)
    (doubleCount : ∑x∈blue,R x=E*J)
    (ap : ∀j∈Icc 3 k,0≤A j) (bp : ∀j∈Icc 1 L,0≤B j)
    (conflicts : ∀j∈Icc 3 k,F j≤A j*(n:ℝ)^(a*j+t))
    (hazards : ∀j∈Icc 1 L,W j≤B j*(n:ℝ)^(a*j+t-1))
    (selection : E*fraction η D K-(∑x∈blue,R x*fraction η D K/(η*D))
      -(∑j∈Icc 3 k,(j:ℝ)*F j*(fraction η D K)^j/((C:ℝ)*(D:ℝ)^(j-1)))
      -(∑j∈Icc 1 L,(j:ℝ)*W j*(fraction η D K)^j)≤kept) :
    (1-δ)*(n.choose t:ℝ)*D≤kept*J := by
  have nn : (0:ℝ)<n := by exact_mod_cast s.npos
  have kp : 0<K := lt_of_lt_of_le (by positivity) regular
  have deg (x : Y) (hx : x∈blue) := s.accuracy pos kp.le (root x hx)
  have cards : (blue.card:ℝ)*((1-η)*K)≤E*J := by
    rw [←doubleCount]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=blue) (fun x hx=>(deg x hx).1)
  have count := raw_plentiful (D:=D) pos small kp (Nat.cast_nonneg (n.choose t)) many cards
  have trim := trim_scale (N:=(n.choose t:ℝ)) blue R pos s.dpos
    (fun x hx=>scaled_degree pos small kp (deg x hx).2) (by exact_mod_cast few) s.capacity jp (by positivity)
  have heavy := conflict_scale pos small rp s.npos s.dpos s.cpos regular jp (by positivity)
    s.choose s.heavy ap conflicts
  have dense := dense_scale pos small rp s.npos tp regular jp (by positivity)
    s.choose s.dense bp hazards
  have slack := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right accuracy (Nat.cast_nonneg (α:=ℝ) (n.choose t)))
    (Nat.cast_nonneg (α:=ℝ) D)
  linarith only [count,trim,heavy,dense,slack,mul_le_mul_of_nonneg_right selection jp]

end
end BrownErdosSos.Packing.Thin
