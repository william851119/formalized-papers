import ConvexHoles.RiemannJets

namespace ConvexHoles
open Finsupp Module WithZero
open scoped WithZero
noncomputable section

variable {P Q K : Type*} [Field K] [Algebra BitField K]

/-- Transport of the divisor degree across an equivalence of place
indices preserving their actual residue degrees. -/
theorem degree_reindex (e : P ≃ Q) (d : P → ℕ) (d' : Q → ℕ) (same : ∀ p,d' (e p)=d p)
    (D : P →₀ ℤ) : divisorDegree d' ((Finsupp.domCongr e) D)=divisorDegree d D := by
  classical
  induction D using Finsupp.induction with
  | zero => simp
  | single_add p n f h hn ih =>
    rw [map_add,map_add,map_add,ih]
    simp [Finsupp.domCongr_apply,equivMapDomain_single,divisorDegree,liftAddHom_apply,same]

/-- Divisor spaces are the same subspace of functions after relabeling
all their valuations by a bijection. -/
theorem space_reindex (e : P ≃ Q) (v : P → Valuation K ℤᵐ⁰) (w : Q → Valuation K ℤᵐ⁰)
    (same : ∀ p,w (e p)=v p) (D : P →₀ ℤ) :
    divisorSpace w ((Finsupp.domCongr e) D)=divisorSpace v D := by
  ext f
  change (∀q,w q f≤exp (((Finsupp.domCongr e) D) q)) ↔ ∀p,v p f≤exp (D p)
  rw [←e.forall_congr_right]
  simp only [Finsupp.domCongr_apply,equivMapDomain_apply,Equiv.symm_apply_apply,same]

/-- An effective finite polar divisor can be pulled back along the
same equivalence without changing the functions it contains. -/
theorem effective_poles_reindex (e : P ≃ Q) (v : P → Valuation K ℤᵐ⁰) (w : Q → Valuation K ℤᵐ⁰)
    (same : ∀ p,w (e p)=v p) {f : K} (finite : ∃ D : Q →₀ ℤ,0≤D ∧ f∈divisorSpace w D) :
    ∃ D : P →₀ ℤ,0≤D ∧ f∈divisorSpace v D := by
  obtain ⟨C,eff,hf⟩ := finite
  let D := (Finsupp.domCongr e).symm C
  refine ⟨D,?_,?_⟩
  · intro p
    change 0≤C (e p)
    exact eff _
  · rw [←space_reindex e v w same D]
    simpa only [D,AddEquiv.apply_symm_apply] using hf

end
end ConvexHoles
