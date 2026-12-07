import Oddtown.LowerProjectiveParameters
import Oddtown.LowerPrescribed

namespace Oddtown
open Finset Matrix
open scoped Classical
noncomputable section

/-- Largest degree in (5), over ordered pairs of distinct prime factors. -/
def maxBlockDegree (ℓ : ℕ) : ℕ :=
  (univ : Finset (ℓ.primeFactors × ℓ.primeFactors)).sup fun p =>
    if p.1=p.2 then 0 else blockDegree p.1 p.2

theorem blockDegree_le_max {ℓ : ℕ} {i t : ℓ.primeFactors} (ne : t≠i) :
    blockDegree i t ≤ maxBlockDegree ℓ := by
  simpa only [maxBlockDegree,if_neg ne.symm] using (le_sup (f:=fun p : ℓ.primeFactors × ℓ.primeFactors =>
    if p.1=p.2 then 0 else blockDegree p.1 p.2) (mem_univ (i,t)))

theorem primeFactors_six : (6:ℕ).primeFactors={2,3} := by
  rw [show (6:ℕ)=2*3 by decide,Nat.primeFactors_mul (by decide) (by decide),
    Nat.Prime.primeFactors Nat.prime_two,Nat.Prime.primeFactors Nat.prime_three]
  rfl

theorem degree_six {i t : (6:ℕ).primeFactors} (ne : t≠i) : blockDegree i t = 2 := by
  have vals (j : (6:ℕ).primeFactors) : j.val=2 ∨ j.val=3 := by
    simpa [primeFactors_six] using j.2
  have pp (j : (6:ℕ).primeFactors) : primePower j=j.val := by
    rcases vals j with a|a <;> unfold primePower <;> rw [a,show (6:ℕ)=2*3 by decide,
      Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply] <;>
      norm_num [Nat.Prime.factorization Nat.prime_two,Nat.Prime.factorization Nat.prime_three,Finsupp.single_apply]
  let d (p q t : ℕ) := orderOf (t:ZMod p)*q.totient
  change d (primePower i) (primePower t) t.val=2
  rw [pp,pp]
  rcases vals i with hi|hi <;> rcases vals t with ht|ht
  · exact (ne (Subtype.ext (ht.trans hi.symm))).elim
  · rw [hi,ht]; dsimp only [d]
    rw [show (↑(3:ℕ):ZMod 2)=1 by decide,orderOf_one,Nat.totient_prime Nat.prime_three]
  · rw [hi,ht]; dsimp only [d]
    rw [show orderOf ((2:ℕ):ZMod 3)=2 from orderOf_eq_prime (by decide) (by decide),
      Nat.totient_prime Nat.prime_two]
  · exact (ne (Subtype.ext (ht.trans hi.symm))).elim

theorem maxBlockDegree_six : maxBlockDegree 6=2 := by
  apply Nat.le_antisymm
  · apply Finset.sup_le
    rintro ⟨i,t⟩ _
    split
    · omega
    · rename_i ne
      exact (degree_six (i:=i) (t:=t) (fun eq => ne eq.symm)).le
  · let i : (6:ℕ).primeFactors := ⟨2,by simp [primeFactors_six]⟩
    let t : (6:ℕ).primeFactors := ⟨3,by simp [primeFactors_six]⟩
    have ne : t≠i := fun eq => (by decide : (3:ℕ)≠2) (congrArg Subtype.val eq)
    exact (degree_six ne).symm.le.trans (blockDegree_le_max ne)

/-- Translate the real-scale construction into hypotheses for the block
diagonal filling step, preserving the exponent in (7). -/
theorem prescribed_of_scales {ℓ : ℕ} (pos : ℓ≠0) (hω : 2≤ℓ.primeFactors.card)
    {c K R₀ : ℝ} (hc : 0<c) (hK : 0<K) (hR : 2≤R₀)
    (scales : ∀ (i : ℓ.primeFactors) (R : ℝ), R₀≤R → ∃ d : ℕ, c*R≤d ∧ (d:ℝ)≤R ∧
      ∃ A : Matrix (Fin d) (Fin d) (ZMod ℓ), OddRows A ∧ ∀ t : ℓ.primeFactors, t≠i →
        (innerRank (A.map (component pos t)):ℝ) ≤ K*R^(scaleExponent ℓ.primeFactors.card)*
          (log₂ R)^(blockDegree i t)) :
    ∃ K' : ℝ, 0<K' ∧ ∀ (i : ℓ.primeFactors) (m : ℕ), 2≤m →
      RankBlock pos i m (K'*blockCost ℓ.primeFactors.card (maxBlockDegree ℓ+1) m) := by
  letI : Nontrivial (ZMod ℓ) := ZMod.nontrivial_iff.mpr (by rintro rfl; simp at hω)
  apply fill_prescribed_order (R₀:=⌈R₀⌉₊) pos hω hc hK (by exact_mod_cast hR.trans (Nat.le_ceil R₀))
  intro i r hr
  have threshold : R₀≤r := (Nat.le_ceil R₀).trans (by exact_mod_cast hr)
  obtain ⟨d,size,dim,A,good,rank⟩ := scales i r threshold
  refine ⟨d,size,by exact_mod_cast dim, A,good,?_⟩
  intro t diff
  have lg : 1≤log₂ r := by
    have h := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by norm_num : (0:ℝ)<2) (hR.trans threshold)
    simpa [log₂,Real.logb_self_eq_one (b:=2) (by norm_num)] using h
  apply (rank t diff).trans
  rw [blockCost,←mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ lg (blockDegree_le_max diff)) (by positivity)

end
end Oddtown
