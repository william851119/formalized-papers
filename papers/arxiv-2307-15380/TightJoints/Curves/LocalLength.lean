import TightJoints.Curves.Basic
import Mathlib.RingTheory.Filtration

namespace TightJoints.Curves

open Module Ideal
noncomputable section
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R] [IsDomain R] [IsNoetherianRing R]

/-- For a nonzero proper ideal of a Noetherian domain, all consecutive
powers differ. This also applies at singular closed points of a curve. -/
theorem power_strict (J : Ideal R) (proper : J ≠ ⊤) (nonzero : J ≠ ⊥) (i : ℕ) :
    J ^ (i+1) < J ^ i := by
  refine lt_of_le_of_ne (Ideal.pow_le_pow_right (by omega)) ?_
  intro eq
  have same (n : ℕ) : J ^ (i + n) = J ^ i := by
    induction n with
    | zero => simp
    | succ n ih => rw [← Nat.add_assoc, pow_succ, ih, ← pow_succ, eq]
  have zero : J ^ i ≤ ⊥ := by
    rw [← J.iInf_pow_eq_bot_of_isDomain proper]
    apply le_iInf
    intro n
    rcases le_total n i with h | h
    · exact Ideal.pow_le_pow_right h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (same j).symm.le
  obtain ⟨x, hx, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nonzero
  exact pow_ne_zero i ne (zero (Ideal.pow_mem_pow hx i))

/-- The local length lower bound in Proposition 2.12. Successive powers
of the point ideal give r strict inclusions in the quotient by its r-th power. -/
theorem power_colength (J : Ideal R) (proper : J ≠ ⊤) (nonzero : J ≠ ⊥) (r : ℕ)
    [FiniteDimensional K (R ⧸ J ^ r)] : r ≤ finrank K (R ⧸ J ^ r) := by
  let q := Ideal.Quotient.mk (J ^ r)
  let L (i : ℕ) := ((J ^ i).map q).restrictScalars K
  have step (i : ℕ) (hr : i < r) : L (i+1) < L i := by
    change ((J ^ (i+1)).map q).restrictScalars K < ((J ^ i).map q).restrictScalars K
    rw [Submodule.restrictScalars_lt]
    refine lt_of_le_not_ge (Ideal.map_mono (Ideal.pow_le_pow_right (by omega))) ?_
    intro le
    apply (power_strict J proper nonzero i).not_ge
    intro x hx
    have hx' := le (Ideal.mem_map_of_mem q hx)
    obtain ⟨y, hy, same⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp hx'
    have difference : x-y ∈ J ^ (i+1) := Ideal.pow_le_pow_right (by omega : i+1 ≤ r)
      (Ideal.Quotient.eq.mp same.symm)
    simpa using (J ^ (i+1)).add_mem difference hy
  have total (i : ℕ) (hr : i ≤ r) : i + finrank K (L i) ≤ finrank K (L 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have lower := ih (by omega)
      have higher := Submodule.finrank_lt_finrank_of_lt (step i (by omega))
      omega
  exact (Nat.le_add_right r _).trans ((total r le_rfl).trans (Submodule.finrank_le (L 0)))

end
end TightJoints.Curves
