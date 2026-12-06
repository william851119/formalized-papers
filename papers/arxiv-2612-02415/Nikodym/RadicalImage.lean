import Nikodym.RadicalIndependence
import Mathlib.Algebra.Ring.Subring.Basic

namespace Nikodym

def positiveSigns : (n : ℕ) → Signs n
  | 0 => ()
  | n+1 => (positiveSigns n,true)

private def rootsThrough (p : ℕ → ℕ) (n : ℕ) : Set ℝ :=
  {x | ∃ i < n, x = Real.sqrt (p i)}

/-- The unsigned real evaluation has image precisely ℤ[√p₁,…,√pₙ]. -/
theorem radical_image (p : ℕ → ℕ) (n : ℕ) :
    (realEval p n (positiveSigns n)).range =
      Subring.closure {x : ℝ | ∃ i < n, x = Real.sqrt (p i)} := by
  change _ = Subring.closure (rootsThrough p n)
  induction n with
  | zero =>
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact intCast_mem _ (show ℤ from x)
    · apply Subring.closure_le.mpr
      rintro _ ⟨i,hi,_⟩
      omega
  | succ n ih =>
    let φ := realEval p n (positiveSigns n)
    let ψ := realEval p (n+1) (positiveSigns (n+1))
    have eval (x : radicalOrder p (n+1)) : ψ x = φ x.re + φ x.im*Real.sqrt (p n) := rfl
    have roots : rootsThrough p n ⊆ rootsThrough p (n+1) := by
      rintro _ ⟨i,hi,rfl⟩
      exact ⟨i,by omega,rfl⟩
    have latest : Real.sqrt (p n) ∈ rootsThrough p (n+1) := ⟨n,by omega,rfl⟩
    have old : φ.range ≤ Subring.closure (rootsThrough p (n+1)) :=
      ih.le.trans (Subring.closure_mono roots)
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      change ψ x ∈ _
      rw [eval]
      exact Subring.add_mem _ (old (φ.mem_range_self _))
        (Subring.mul_mem _ (old (φ.mem_range_self _)) (Subring.subset_closure latest))
    · apply Subring.closure_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      by_cases eq : i = n
      · subst i
        refine RingHom.mem_range.mpr ⟨(⟨0,1⟩ : QuadraticAlgebra (radicalOrder p n) (p n : radicalOrder p n) 0),?_⟩
        change φ 0 + φ 1 * Real.sqrt (p n) = _
        simp
      · have mem : Real.sqrt (p i) ∈ Subring.closure (rootsThrough p n) :=
          Subring.subset_closure ⟨i,by omega,rfl⟩
        rw [← ih] at mem
        obtain ⟨x,hx⟩ := RingHom.mem_range.mp mem
        refine RingHom.mem_range.mpr ⟨(⟨x,0⟩ : QuadraticAlgebra (radicalOrder p n) (p n : radicalOrder p n) 0),?_⟩
        change φ x + φ 0 * Real.sqrt (p n) = _
        simpa using hx

end Nikodym
