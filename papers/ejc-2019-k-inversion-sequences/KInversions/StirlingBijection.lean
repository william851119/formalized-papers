import KInversions.StirlingGrowth
import KInversions.StirlingBlocks
import KInversions.ColoredGrowth
import KInversions.Arrays
import KInversions.BlockEncoding
import KInversions.Lex

namespace KInversions

private def emptyStirlingEquiv (k : ℕ) : Stirling 0 k ≃ BlockPerm 0 k where
  toFun _ := ⟨Equiv.refl _, Fin.elim0, fun i => Fin.elim0 i⟩
  invFun _ := default
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := BlockPerm.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- Φ in Lemma 12. Remove the largest run, apply Φ to the remaining word,
then reinsert the largest letter in the colored permutation at its matching slot. -/
noncomputable def stirlingPhi (k : ℕ) (hk : 0<k) :
    (n : ℕ) → Stirling n k ≃ BlockPerm n k
  | 0 => emptyStirlingEquiv k
  | n+1 => (stirlingGrowth n k hk).trans
      (((stirlingPhi k hk n).prodCongr (Equiv.refl _)).trans (coloredGrowth n k hk).symm)

theorem stirlingPhi_insert {n k} (hk : 0<k) (σ : Stirling n k) (s : Option (Fin n × Fin k)) :
    stirlingPhi k hk (n+1) ((stirlingGrowth n k hk).symm (σ,s))=
      (coloredGrowth n k hk).symm (stirlingPhi k hk n σ,s) := by
  simp [stirlingPhi]

/-- Lemma 12. The recursive bijection preserves both sets of values. -/
theorem lemma12 {n k} (hk : 0<k) (σ : Stirling n k) :
    stirRecordValues σ = permRecordValues (stirlingPhi k hk n σ).perm ∧
    stirAscPlateauValues σ = permAscValues (stirlingPhi k hk n σ).perm := by
  induction n with
  | zero => exact ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨⟨τ,s⟩,rfl⟩ := (stirlingGrowth n k hk).symm.surjective σ
    obtain ⟨records,plateaux⟩ := ih τ
    rw [stirlingPhi_insert]
    constructor
    · ext b
      cases b using Fin.lastCases with
      | last => rw [stirlingGrowth_record_new,coloredGrowth_record_new]
      | cast b => rw [stirlingGrowth_record_old,coloredGrowth_record_old,records]
    · ext b
      cases b using Fin.lastCases with
      | last => rw [stirlingGrowth_asc_new,coloredGrowth_asc_new]
      | cast b => rw [stirlingGrowth_asc_old,coloredGrowth_asc_old,plateaux]

/-- The composite Ψ of Theorem 14. -/
noncomputable def stirlingPsi {n k} (hk : 0<k) : Stirling n k ≃ InvSeq n k :=
  (stirlingPhi k hk n).trans ((betaEquiv n k).symm.trans (alpha.symm.trans (phi hk).symm))

/-- Theorem 14. The number of ascent plateaus is the number of ascents
in the image inversion sequence. -/
theorem theorem14 {n k} (hk : 0<k) (σ : Stirling n k) :
    (stirAscPlateauValues σ).card=(invAscSet (stirlingPsi hk σ)).card := by
  rw [(lemma12 hk σ).2,card_permAscValues,phi_ascSet hk,alpha_ascSet]
  simp only [stirlingPsi,Equiv.trans_apply,Equiv.apply_symm_apply]
  have eq := beta_asc ((betaEquiv n k).symm (stirlingPhi k hk n σ))
  simpa only [Equiv.apply_symm_apply] using congrArg Finset.card eq

/-- Corollary 15. Evaluating the two ascent enumerators in any commutative
semiring gives the same sum. Taking x to be the polynomial indeterminate
recovers the polynomial identity. -/
theorem corollary15 {n k} (hk : 0<k) {R : Type*} [CommSemiring R] (x : R) :
    (∑ σ : Stirling n k,x^(stirAscPlateauValues σ).card) =
      ∑ e : InvSeq n k,x^(invAscSet e).card :=
  Fintype.sum_equiv (stirlingPsi hk) _ _ (fun σ => congrArg (x^·) (theorem14 hk σ))

/-- The cardinality product at the beginning of Section 3. -/
theorem stirling_card (n k : ℕ) (hk : 0<k) :
    Fintype.card (Stirling n k)=∏ i : Fin n,(i.val*k+1) := by
  rw [Fintype.card_congr (stirlingPsi hk)]
  simp [InvSeq,Fintype.card_pi]

end KInversions
