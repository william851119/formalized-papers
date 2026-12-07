import RedBlue.Radial

namespace RedBlue
open ConvexHoles Real Set
open scoped Classical
noncomputable section

/-- Cut at the terminal boundary direction of an oriented closed halfplane.
Then both boundary rays lie in the same closed interval of width π. -/
theorem halfplane_cut_angle (L : Space 2 →ₗ[ℝ] ℝ) (nz : L≠0) (a : Space 2) :
    ∃ t : ℝ, -π≤t ∧ t≤π ∧ ∀ x : Space 2, x≠a →
      (L a≤L x ↔ t+π ≤ cutAngle t a x) := by
  let e (j : Fin 2) := EuclideanSpace.single j (1 : ℝ)
  let u := L (e 0)
  let v := L (e 1)
  have ev (x : Space 2) : L x=x 0*u+x 1*v := by
    have exp : x=x 0 • e 0 + x 1 • e 1 := by
      ext i
      fin_cases i <;> simp [e,PiLp.add_apply,PiLp.smul_apply]
    calc L x = L (x 0 • e 0 + x 1 • e 1) := congrArg L exp
         _ = _ := by simp [u,v]
  let q : Space 2 := WithLp.toLp 2 ![a 0-v, a 1+u]
  have q0 : q 0 = a 0-v := rfl
  have q1 : q 1 = a 1+u := rfl
  have qa : q≠a := by
    intro h
    have h0 := congrArg (fun p : Space 2 => p 0) h
    have h1 := congrArg (fun p : Space 2 => p 1) h
    change a 0-v=a 0 at h0
    change a 1+u=a 1 at h1
    apply nz
    ext x
    simp [ev x,show u=0 by linarith,show v=0 by linarith]
  let t := rawAngle a q
  have lo : -π≤t := (Complex.neg_pi_lt_arg _).le
  have hi : t≤π := Complex.arg_le_pi _
  have cq : cutAngle t a q = t+2*π := if_pos le_rfl
  refine ⟨t,lo,hi,?_⟩
  intro x xa
  have area : planarOrientation a q x = L a-L x := by
    unfold planarOrientation
    rw [q0,q1,ev x,ev a]; ring
  have eq := det_cutAngle t a q x
  rw [area,cq] at eq
  let s := cutAngle t a x
  have sign : L a≤L x ↔ sin (s-(t+2*π))≤0 := by
    rw [←sub_nonpos,eq]
    have pos := mul_pos (norm_pos_iff.mpr (rayVector_ne qa))
      (norm_pos_iff.mpr (rayVector_ne xa))
    exact ⟨fun h => le_of_not_gt (fun hp => h.not_gt (mul_pos pos hp)),mul_nonpos_of_nonneg_of_nonpos pos.le⟩
  rw [sign]
  change sin (s-(t+2*π))≤0 ↔ t+π≤s
  obtain ⟨ls,hs⟩ := cutAngle_bounds lo hi a x
  change t<s at ls
  change s≤t+2*π at hs
  constructor
  · intro hn
    by_contra! small
    have hp := sin_pos_of_pos_of_lt_pi (show 0<s-t by linarith) (show s-t<π by linarith)
    rw [show s-(t+2*π)=s-t-2*π by ring,sin_sub_two_pi] at hn
    exact hn.not_gt hp
  · intro h
    exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)

end
end RedBlue
