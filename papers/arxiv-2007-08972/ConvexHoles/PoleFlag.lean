import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free

namespace ConvexHoles
open Module Submodule Set
noncomputable section

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Choose one sequence of functions adapted to all sufficiently large
one-place Riemann–Roch spaces. The first m functions are a basis of
the m-dimensional space W m at every level m≥start. -/
theorem exists_pole_flag_basis (W : ℕ → Submodule k V)
    [∀ m,FiniteDimensional k (W m)] (mono : Monotone W) (start : ℕ)
    (rank : ∀ m,start≤m → finrank k (W m)=m) :
    ∃ u : ℕ → V,∀ m,start≤m →
      LinearIndependent k (fun j : Fin m => u j) ∧
        span k (u '' Iio m)=W m := by
  let base := Module.finBasisOfFinrankEq k (W start) (rank _ le_rfl)
  have extra (n : ℕ) : ∃ x : V, x∈W (start+n+1) ∧ x∉W (start+n) := by
    by_contra! none
    have eq := le_antisymm (mono (Nat.le_succ _)) (show W (start+n+1)≤W (start+n) from none)
    have h := congrArg (fun M : Submodule k V => finrank k M) eq
    change finrank k (W (start+n))=finrank k (W (start+n+1)) at h
    rw [rank (start+n) (by omega),rank (start+n+1) (by omega)] at h
    omega
  choose next inside outside using extra
  let u : ℕ → V := fun n => if h : n<start then (base ⟨n,h⟩ : V) else next (n-start)
  have mem (m : ℕ) (hm : start≤m) (j : Fin m) : u j ∈ W m := by
    dsimp [u]
    split_ifs with h
    · exact mono hm (base ⟨j,h⟩).property
    · exact mono (by omega) (inside (j.val-start))
  have im (m : ℕ) : u '' Iio m=range (fun j : Fin m => u j) := by
    ext x
    constructor
    · rintro ⟨j,hj,rfl⟩; exact ⟨⟨j,hj⟩,rfl⟩
    · rintro ⟨j,rfl⟩; exact ⟨j,j.isLt,rfl⟩
  have whole (m : ℕ) (hm : start≤m) (li : LinearIndependent k (fun j : Fin m => u j)) :
      span k (range (fun j : Fin m => u j))=W m := by
    apply Submodule.eq_of_le_of_finrank_eq (span_le.mpr (by rintro _ ⟨j,rfl⟩; exact mem m hm j))
    simpa [rank m hm] using finrank_span_eq_card li
  refine ⟨u,?_⟩
  intro m hm
  rw [im]
  suffices li : LinearIndependent k (fun j : Fin m => u j) from ⟨li,whole m hm li⟩
  induction m,hm using Nat.le_induction with
  | base =>
    have eqn : (fun j : Fin start => u j)=(W start).subtype ∘ base := by
      funext j
      simp [u,j.isLt]
    rw [eqn]
    exact base.linearIndependent.map' _ (LinearMap.ker_eq_bot_of_injective (W start).injective_subtype)
  | succ m hm ih =>
    have eqn : (fun j : Fin (m+1) => u j)=Fin.snoc (fun j : Fin m => u j) (u m) := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
    rw [eqn,linearIndependent_fin_snoc,whole m hm ih]
    refine ⟨ih,?_⟩
    have eqm : start+(m-start)=m := by omega
    simpa [u,not_lt.mpr hm,eqm] using outside (m-start)

end
end ConvexHoles
