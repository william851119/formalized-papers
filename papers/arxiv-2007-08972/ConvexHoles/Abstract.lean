import ConvexHoles.MainBounds

namespace ConvexHoles

/-- The abstract's arbitrarily large configurations. The same set realizes the bound
simultaneously for all hole sizes. The numerical constant is uniform in the dimension. -/
theorem arbitrarily_large_bounded_holes {d : ℕ} (hd : 2≤d) (N : ℕ) :
    ∃ V : Finset (Space d), N≤V.card ∧ GeneralPosition V ∧
      ∀ A : Finset (Space d), IsHole V A → (A.card:ℝ)≤4200*((4:ℝ)^d*d*Real.log d) := by
  obtain ⟨T,pos,upper,nets⟩ := exists_third_error d hd
  obtain ⟨X,net,cube⟩ := nets N
  obtain ⟨V,sz,gp,bound⟩ := proposition_five hd net cube (by exact_mod_cast pos) (by norm_num) (by norm_num)
  have size : X.card=2^N*T := by exact_mod_cast net.size
  refine ⟨V,?_,gp,fun A h => (bound A h).trans (third_error_bound hd pos upper)⟩
  rw [sz,size]
  exact (Nat.lt_two_pow_self (n:=N)).le.trans (Nat.le_mul_of_pos_right _ pos)

end ConvexHoles
