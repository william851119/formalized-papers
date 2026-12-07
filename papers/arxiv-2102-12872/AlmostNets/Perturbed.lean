import AlmostNets.TraceRank
import AlmostNets.PowerRank
import AlmostNets.RankEstimates

namespace AlmostNets
open Matrix Finset
open scoped Classical
noncomputable section
variable {ι τ : Type*} [Fintype ι] [Fintype τ]

/-- A perturbed Hermitian identity with a t-dimensional factorization.
The estimate is applied to arbitrary principal submatrices and their entrywise powers. -/
theorem perturbed_factor (U : Matrix ι τ ℂ) (V : Matrix τ ι ℂ) (δ : ℝ)
    (hδ : 0<δ) (small : δ≤1/2) (large : 1 ≤ (Fintype.card ι : ℝ)*δ^2)
    (herm : (U*V).IsHermitian) (diag : ∀ i, (U*V) i i=1)
    (off : ∀ i j, i≠j → ‖(U*V) i j‖ ≤ δ) :
    (Real.log 2/32)*((δ^2)⁻¹*Real.log (Fintype.card ι)/Real.log ((δ^2)⁻¹)) ≤ Fintype.card τ := by
  classical
  have dp : 0<δ^2 := sq_pos_of_pos hδ
  have ds : δ^2≤(1/2:ℝ)^2 := pow_le_pow_left₀ hδ.le small _
  apply alon_numeric
  · rw [inv_eq_one_div,le_div_iff₀ dp]
    linarith
  · rwa [inv_eq_one_div,div_le_iff₀ dp]
  intro r M _ hm hM
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin M)≤Fintype.card ι by simpa using hM)
  let X : Matrix (Fin M) τ ℂ := U.submatrix e id
  let Z : Matrix τ (Fin M) ℂ := V.submatrix id e
  have fac (i j : Fin M) : (X*Z) i j = (U*V) (e i) (e j) := rfl
  let W := Matrix.of (fun i j : Fin M ↦ ((X*Z) i j)^r)
  have hp : W.IsHermitian := by
    ext i j
    change star (((X*Z) j i)^r) = ((X*Z) i j)^r
    rw [star_pow,fac,fac]
    exact congrArg (· ^r) (congrFun (congrFun herm (e i)) (e j))
  have hd (i : Fin M) : W i i=1 := by simp [W,fac,diag]
  have ho (i j : Fin M) (ne : i≠j) : ‖W i j‖ ≤ δ^r := by
    simpa only [W,Matrix.of_apply,norm_pow,fac] using
      pow_le_pow_left₀ (norm_nonneg _) (off (e i) (e j) (e.injective.ne ne)) r
  have low := perturbed_rank_bound W hp (δ^r) hd ho
  have up : (W.rank : ℝ) ≤ Nat.multichoose (Fintype.card τ) r := by
    exact_mod_cast entrywise_power_rank X Z r
  simp only [Fintype.card_fin] at low
  have mp : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have one : 0≤1+(M:ℝ)*(δ^r)^2 := by positivity
  have h := low.trans (mul_le_mul_of_nonneg_right up (mul_nonneg mp.le one))
  have h' : (M:ℝ) ≤ (1+M*(δ^r)^2)*(Nat.multichoose (Fintype.card τ) r : ℝ) := by
    apply (le_of_mul_le_mul_left _ mp)
    nlinarith only [h]
  simpa [inv_pow,div_eq_mul_inv,← pow_mul,Nat.mul_comm] using h'

end
end AlmostNets
