import Spread.RealConditions
import Spread.Moment

namespace Spread
open Kakeya
open scoped Classical
noncomputable section

/-- Equation (4.1). Taking the conditions inside V first gives its middle term.
The quotient by the joint kernel records exactly the part of V detected by
the simultaneous map. -/
theorem global_codimension_chain {F : Type*} [Field F] {E : Type*} [AddCommGroup E] [Module F E]
    {ι : Type*} [Fintype ι] (V : Submodule F E) (W : ι → Submodule F E)
    [∀ i, Module.Finite F (E ⧸ W i)]
    (van : ∀ f ∈ V, (∀ i, f ∈ W i) → f=0) :
    let K := fun i => (W i).comap V.subtype
    Module.finrank F V = Module.finrank F (V ⧸ ⨅ i, K i) ∧
    Module.finrank F (V ⧸ ⨅ i, K i) ≤ ∑ i, Module.finrank F (V ⧸ K i) ∧
    (∑ i, Module.finrank F (V ⧸ K i)) ≤ ∑ i, Module.finrank F (E ⧸ W i) := by
  let K := fun i => (W i).comap V.subtype
  let φ := fun i => (W i).mkQ.comp V.subtype
  have ker (i : ι) : (φ i).ker = K i := by simp [φ,K,LinearMap.ker_comp]
  haveI (i : ι) : Module.Finite F (V ⧸ K i) := by
    rw [←ker]
    exact Module.Finite.equiv (φ i).quotKerEquivRange.symm
  have joint : (⨅ i, K i) = ⊥ := by
    apply bot_unique
    intro f hf
    apply (Submodule.mem_bot ..).mpr
    apply Subtype.ext
    exact van _ f.property (fun i => (iInf_le K i) hf)
  have eq := (Submodule.quotEquivOfEqBot (⨅ i, K i) joint).finrank_eq
  let map := LinearMap.pi fun i => (K i).mkQ
  have kerMap : map.ker = ⨅ i, K i := by simp [map,LinearMap.ker_pi]
  refine ⟨eq.symm,?_,?_⟩
  · have h := Submodule.finrank_le map.range
    rw [←map.quotKerEquivRange.finrank_eq,kerMap,Module.finrank_pi_fintype] at h
    exact h
  · apply Finset.sum_le_sum
    intro i _
    change Module.finrank F (V ⧸ K i) ≤ _
    rw [←ker,(φ i).quotKerEquivRange.finrank_eq]
    exact Submodule.finrank_le _

/-- The finite global count used before taking the jet-order limit. Each normalized
slope at a marked point is counted once. -/
theorem global_count {F : Type*} [Field F] {s γ n U V : ℕ} {ι : Type*} [Fintype ι]
    {c : ℝ} (hn : 0<n) (p : ι → Fin (s+1) → F) (B : ι → Finset (Fin s → F))
    (u : ι → ℝ) (hu : ∀ i, 0<u i)
    (van : ∀ f ∈ Spread.testSpace F s U V,
      (∀ i, f ∈ realPointSpace γ n (c*n) (p i) (B i)) → f=0) :
    Module.finrank F (Spread.testSpace F s U V) ≤ ∑ i, localCount s γ (B i).card (u i) c n := by
  obtain ⟨eq,le,le'⟩ := global_codimension_chain (Spread.testSpace F s U V)
    (fun i => realPointSpace γ n (c*n) (p i) (B i)) van
  exact eq.le.trans (le.trans (le'.trans (Finset.sum_le_sum fun i _ =>
    real_codimension_bound γ n (hu i) hn (p i) (B i))))

end
end Spread
