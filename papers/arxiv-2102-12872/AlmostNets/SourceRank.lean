import AlmostNets.Realification
import AlmostNets.Gram

namespace AlmostNets
open Matrix
open scoped Classical ComplexConjugate
noncomputable section

/-- The real matrix (A + conjugate A)/2 used on page 8, together with both
rank comparisons and its perturbed-identity lower bound. -/
theorem source_rank_chain {q d k n : ℕ} [NeZero q] {m ε : ℝ} {P : Finset (Point d)}
    (net : IsAlmostNet q n m ε P) (hq : 2≤q) (hm : 0<m) (ep : 0<ε) (small : ε<1/4)
    (large : 1≤(d.choose k:ℝ)*(2*ε)^2) (hd : 2*k≤d)
    (B : BasicBox q d) (hn : B.level+2*k=n) :
    let A := gram k B P
    let R := A.map Complex.re
    (∀ i j, (R i j:ℂ)=(A i j+conj (A i j))/2) ∧
      (Real.log 2/32)*(((2*ε)^2)⁻¹*Real.log (d.choose k)/Real.log (((2*ε)^2)⁻¹))≤R.rank ∧
      R.rank≤2*A.rank ∧ A.rank≤B.count P := by
  classical
  let A := gram k B P
  let R := A.map Complex.re
  have h := gram_hermitian k B P
  obtain ⟨diag,off⟩ := claim_six net hq hm ep.le (by linarith) hd B hn
  have sy : R.IsSymm := by
    ext i j
    have eq : star (A i j) = A j i := congrFun (congrFun h j) i
    simpa [R,Matrix.map_apply,Complex.star_def] using (congrArg Complex.re eq).symm
  have dj (i : Row d k) : R i i=1 := by simp [R,A,diag]
  have od (i j : Row d k) (ne : i≠j) : |R i j|≤2*ε := (Complex.abs_re_le_norm _).trans (off i j ne)
  have rk := real_perturbed_identity R (2*ε) (by positivity) (by linarith) (by simpa [row_card] using large) sy dj od
  refine ⟨fun i j ↦ ?_,by simpa [row_card] using rk,real_part_rank A,?_⟩
  · change ((A i j).re : ℂ)=(A i j+conj (A i j))/2
    rw [Complex.add_conj]
    push_cast
    ring
  · unfold gram
    apply (Matrix.rank_mul_le_left ..).trans
    simpa only [Fintype.card_coe] using
      (Matrix.rank_le_card_width ((B.count P:ℂ)⁻¹ • characterMatrix k B P))

end
end AlmostNets
