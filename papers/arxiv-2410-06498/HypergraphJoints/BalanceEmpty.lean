import HypergraphJoints.BalanceLimit

namespace HypergraphJoints.Pattern.Configuration
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {d r : ℕ} {K P : Type*} [Field K] [Fintype P] {H : Pattern d r}
    {L : Fin r → Type*} [∀i,Fintype (L i)] (C : Configuration K H P L)

/-- Lemma 4.6 also holds for the empty joint set, which the cut definition
of connectivity permits. Every rank limit and column sum is then zero. -/
theorem lemma4_6_all (tag : P→ℕ) (inj : Injective tag) (σ : H.Edge→ℝ) (sp : ∀e,0<σ e)
    (W : P→ℝ) (wp : ∀p,0<W p) (conn : C.Connected) :
    ∃(n : ℕ→ℕ) (a : ℕ→P→ℤ) (b : P→(i : Fin r)→L i→ℝ) (lam : ℝ),
      Tendsto n atTop atTop ∧ (∀s,0<n s) ∧
      (∀p i l,Tendsto (fun s=>(C.rankCount tag (a s) (n s) p i l:ℝ)/(n s:ℝ)^(H.dim i)) atTop (𝓝 (b p i l))) ∧
      0≤lam ∧ (∀p i l,0≤b p i l) ∧ (∀p i l,C.point p∉C.flat i l → b p i l=0) ∧
      (∀p,C.minProduct σ p (fun z=>b p z.1 z.2)=lam*W p) ∧
      (∀i l,(∑p,b p i l)≤((H.dim i).factorial:ℝ)⁻¹) := by
  cases isEmpty_or_nonempty P with
  | inr live => exact C.lemma4_6 tag inj σ sp W wp conn
  | inl empty =>
    exact ⟨Nat.succ,fun _ _=>0,fun _ _ _=>0,0,
      tendsto_atTop_mono Nat.le_succ tendsto_id,Nat.zero_lt_succ,
      fun p=>isEmptyElim p,le_rfl,fun p=>isEmptyElim p,fun p=>isEmptyElim p,fun p=>isEmptyElim p,
      fun i _=>by simp only [sum_const_zero]; positivity⟩

end
end HypergraphJoints.Pattern.Configuration
