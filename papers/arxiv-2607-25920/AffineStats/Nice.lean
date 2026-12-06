import AffineStats.Basic

namespace AffineStats

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- Exactly one nonzero point of T lies in the subspace; in the application
the zero frequency also belongs to T. -/
def IsNice (T : Set V) (U : Submodule (ZMod 2) V) : Prop :=
  ∃ γ ∈ T, γ ≠ 0 ∧ γ ∈ U ∧ ∀ ξ ∈ T, ξ ∈ U → ξ = 0 ∨ ξ = γ

abbrev NicePlanes (T : Set V) (a : ℕ) := {U : Plane V a // IsNice T U.val}

/-- With the zero frequency in T the coordinate-free definition says
precisely that the intersection of the two sets is {0,γ}. -/
theorem isNice_iff_inter_pair (T : Set V) (h0 : 0 ∈ T) (U : Submodule (ZMod 2) V) :
    IsNice T U ↔ ∃ γ : V, γ ≠ 0 ∧ T ∩ (U : Set V) = {0,γ} := by
  constructor
  · rintro ⟨γ,hT,hn,hU,only⟩
    refine ⟨γ,hn,Set.ext fun x => ?_⟩
    change (x ∈ T ∧ x ∈ U) ↔ x=0 ∨ x=γ
    exact ⟨fun h => only _ h.1 h.2, fun h => h.elim
      (fun eq => eq ▸ ⟨h0,U.zero_mem⟩) (fun eq => eq ▸ ⟨hT,hU⟩)⟩
  · rintro ⟨γ,hn,pair⟩
    have mem : γ ∈ T ∩ (U : Set V) := by rw [pair]; simp
    refine ⟨γ,mem.1,hn,mem.2,fun ξ hξ hU => ?_⟩
    have : ξ ∈ T ∩ (U : Set V) := ⟨hξ,hU⟩
    rwa [pair] at this

end AffineStats
