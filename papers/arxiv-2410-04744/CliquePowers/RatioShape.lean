import CliquePowers.RatioCritical

namespace CliquePowers

open Finset Set
noncomputable section

/-- The unique stationary point and the two strict monotonicity intervals. -/
structure Peak (f : ℝ → ℝ) (lower s : ℝ) : Prop where
  interior : lower < s
  stationary : ∀ x, lower < x → (deriv f x = 0 ↔ x = s)
  increasing : StrictMonoOn f (Ioc lower s)
  decreasing : StrictAntiOn f (Ici s)

theorem blockRatio_peak {j m n : ℕ} {p : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hp : (n:ℝ) < (p-1)*m) :
    ∃ s, Peak (blockRatio j m n p) ((j+m+n : ℕ) - (1:ℝ)) s := by
  let edge : ℝ := (j+m+n : ℕ)-1
  let q := fun x => reciprocals (j+m) n x / reciprocals j m x
  obtain ⟨s,hs,heq⟩ := reciprocal_critical (j:=j) hm hn hp
  have anti : StrictAntiOn q (Ioi edge) := reciprocal_ratio_anti hm hn
  have early {x : ℝ} (h : edge < x) : (j+m : ℕ)-(1:ℝ) < x := by
    dsimp [edge] at h; push_cast at h ⊢; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have pos {x : ℝ} (h : edge < x) : 0 < blockRatio j m n p x :=
    mul_pos (block_pos h) (Real.rpow_pos_of_pos (block_pos (early h)) _)
  have hd {x : ℝ} (h : edge < x) := (hasDerivAt_blockRatio (p:=p) h).deriv
  refine ⟨s,hs,?_,?_,?_⟩
  · intro x hx
    rw [hd hx, mul_eq_zero, or_iff_right (pos hx).ne', sub_eq_zero,
      ← div_eq_iff (reciprocal_pos hm (early hx)).ne', ← heq]
    exact ⟨fun h => anti.injOn hx hs h, fun h => h ▸ rfl⟩
  · apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    · intro x hx
      exact (hasDerivAt_blockRatio hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [hd hx.1]
      apply mul_pos (pos hx.1)
      have hh := anti hx.1 hs hx.2
      change _ < reciprocals (j+m) n x / reciprocals j m x at hh
      exact sub_pos.mpr ((lt_div_iff₀ (reciprocal_pos hm (early hx.1))).mp (heq ▸ hh))
  · apply strictAntiOn_of_deriv_neg (convex_Ici _)
    · intro x hx
      exact (hasDerivAt_blockRatio (hs.trans_le hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx' := hs.trans hx
      rw [hd hx']
      apply mul_neg_of_pos_of_neg (pos hx')
      have hh := anti hs hx' hx
      change reciprocals (j+m) n x / reciprocals j m x < _ at hh
      exact sub_neg.mpr ((div_lt_iff₀ (reciprocal_pos hm (early hx'))).mp (heq ▸ hh))

theorem hyperRatio_factor {j m n : ℕ} {p x : ℝ} (hx : (j+m+n : ℕ)-(1:ℝ) < x) :
    hyperRatio (j+m+n) (j+m) j p x =
      ((j.factorial:ℝ)*(m.factorial:ℝ)^p/(j+m+n).factorial) * blockRatio j m n p x := by
  have h1 : (j+m : ℕ)-(1:ℝ)<x := by push_cast at hx ⊢; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have h0 : (0+j : ℕ)-(1:ℝ)<x := by push_cast at h1 ⊢; linarith [Nat.cast_nonneg (α:=ℝ) m]
  have A := block_pos h0
  have B := block_pos h1
  have fj : falling x j = block 0 j x := by simp [block_shift]
  have ft : falling x (j+m+n) = block 0 j x * block j m x * block (j+m) n x := by
    have e := block_append 0 (j+m) n x
    rw [block_append 0 j m x] at e
    simpa only [zero_add, block_shift, Nat.cast_zero, sub_zero] using e
  rw [hyperRatio,Nat.add_sub_cancel_left,realChoose,realChoose,realChoose,ft,fj,← block_shift,
    Real.div_rpow B.le (by positivity), blockRatio, Real.rpow_sub B 1 p, Real.rpow_one]
  have hf : (m.factorial:ℝ)^p ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hbp := (Real.rpow_pos_of_pos B p).ne'
  field_simp

theorem Peak.of_factor {f g : ℝ → ℝ} {l s c : ℝ} (h : Peak f l s) (hc : 0 < c)
    (he : ∀ x, l < x → g x = c * f x) (hd : ∀ x, l < x → DifferentiableAt ℝ f x) :
    Peak g l s := by
  refine ⟨h.interior,?_,?_,?_⟩
  · intro x hx
    have eq : g =ᶠ[nhds x] (fun y => c*f y) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => he y hy
    rw [eq.deriv_eq, deriv_const_mul _ (hd x hx), mul_eq_zero, or_iff_right hc.ne']
    exact h.stationary x hx
  · intro a ha b hb hab
    rw [he a ha.1,he b hb.1]
    exact mul_lt_mul_of_pos_left (h.increasing ha hb hab) hc
  · intro a ha b hb hab
    rw [he a (h.interior.trans_le ha),he b (h.interior.trans_le hb)]
    exact mul_lt_mul_of_pos_left (h.decreasing ha hb hab) hc

theorem hyperRatio_peak {t r j : ℕ} {p : ℝ} (hr : j < r) (ht : r < t)
    (hp : ((t-j:ℕ):ℝ)/((r-j:ℕ):ℝ)<p) :
    ∃ s, Peak (hyperRatio t r j p) ((t:ℝ)-1) s := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hr.le
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht.le
  have hm : 0<m := by omega
  have hn : 0<n := by omega
  have hh : (n:ℝ)<(p-1)*m := by
    have e : j+m+n-j=m+n := by omega
    rw [e, Nat.add_sub_cancel_left, div_lt_iff₀ (by exact_mod_cast hm)] at hp
    push_cast at hp; linarith
  obtain ⟨s,hs⟩ := blockRatio_peak (j:=j) hm hn hh
  refine ⟨s,hs.of_factor (c:=(j.factorial:ℝ)*(m.factorial:ℝ)^p/(j+m+n).factorial) (by positivity)
    (fun _ hx => hyperRatio_factor hx) (fun _ hx => (hasDerivAt_blockRatio hx).differentiableAt)⟩

end
end CliquePowers
