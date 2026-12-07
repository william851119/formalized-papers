import Oddtown.Figure

namespace Oddtown
open Finset Matrix Module Submodule Filter
open scoped Classical
noncomputable section

private theorem binary_row_count {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    (M : Matrix I J K) (binary : ∀ i j, M i j=0 ∨ M i j=1)
    (distinct : Function.Injective M) : Fintype.card I≤2^M.rank := by
  let supp (i : I) := univ.filter (fun j => M i j=1)
  have recovers (i : I) : indicator K (supp i)=M i := by
    funext j
    rcases binary i j with h|h <;> simp [indicator,supp,h]
  have inj : Function.Injective supp := fun i i' eq =>
    distinct ((recovers i).symm.trans (eq ▸ recovers i'))
  let V := span K (Set.range M)
  have bound := cube_bound_of_mem V (univ.image supp) (by
    intro A ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    rw [recovers]
    exact subset_span (Set.mem_range_self i))
  rw [rank_eq_finrank_span_row,show M.row=M by rfl]
  simpa [V,card_image_of_injective _ inj] using bound

/-- The two elementary rank bounds from the introduction. -/
theorem figure_trivial_bound {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    (M : Matrix I J K) (binary : ∀ i j, M i j=0 ∨ M i j=1)
    (rows : Function.Injective M) (cols : Function.Injective M.col) :
    max (log₂ (Fintype.card I)) (log₂ (Fintype.card J))≤M.rank := by
  have turn (k d : ℕ) (h : k≤2^d) : log₂ k≤d := by
    rcases Nat.eq_zero_or_pos k with rfl|pos
    · simp [log₂]
    have kr : (0:ℝ)<k := by exact_mod_cast pos
    have hr : (k:ℝ)≤(2:ℝ)^d := by exact_mod_cast h
    simpa [log₂,Real.logb_pow] using Real.logb_le_logb_of_le (b:=2) (by norm_num) kr hr
  refine max_le (turn _ _ (binary_row_count M binary rows)) (turn _ _ ?_)
  simpa using binary_row_count Mᵀ (fun j i => binary i j) cols

private theorem cube_dimension_logs (a b : ℕ) :
    a≤log₂ (2^a+b:ℕ) ∧ log₂ (2^a+b:ℕ)≤a+log₂ (b+1) := by
  have powPos : (0:ℝ)<(2:ℝ)^a := by positivity
  have powOne : (1:ℝ)≤(2:ℝ)^a := one_le_pow₀ (by norm_num)
  have bpos : 0≤(b:ℝ) := Nat.cast_nonneg _
  have h := Real.logb_le_logb_of_le (b:=2) (by norm_num) powPos
    (le_add_of_nonneg_right bpos)
  have h' := Real.logb_le_logb_of_le (b:=2) (by norm_num) (add_pos_of_pos_of_nonneg powPos bpos)
    (show (2:ℝ)^a+b≤2^a*((b:ℝ)+1) by nlinarith [mul_le_mul_of_nonneg_right powOne bpos])
  rw [Real.logb_mul powPos.ne' (by positivity : (b:ℝ)+1≠0)] at h'
  constructor
  · simpa [log₂,Real.logb_pow] using h
  · simpa [log₂,Real.logb_pow] using h'

/-- The logarithms of the row and column counts differ from their
rank a+b by at most a logarithmic additive error. -/
theorem figure_log_dimension (a b : ℕ) :
    (a:ℝ)+b≤log₂ (2^a+b:ℕ)+log₂ (a+2^b:ℕ) ∧
    log₂ (2^a+b:ℕ)+log₂ (a+2^b:ℕ)≤(a:ℝ)+b+2*log₂ ((a:ℝ)+b+1) := by
  obtain ⟨rlo,rhi⟩ := cube_dimension_logs a b
  obtain ⟨clo,chi⟩ := cube_dimension_logs b a
  rw [Nat.add_comm (2^b)] at clo chi
  have linA : log₂ ((a:ℝ)+1)≤log₂ ((a:ℝ)+b+1) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) b])
  have linB : log₂ ((b:ℝ)+1)≤log₂ ((a:ℝ)+b+1) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) a])
  constructor <;> linarith

/-- Uniformly for both block sizes, the sum of the two logarithms is
asymptotic to the rank as a+b tends to infinity. -/
theorem figure_log_dimension_asymptotic {ε : ℝ} (positive : 0<ε) :
    ∃ N : ℕ, ∀ a b : ℕ, N≤a+b →
      (a:ℝ)+b≤log₂ (2^a+b:ℕ)+log₂ (a+2^b:ℕ) ∧
      log₂ (2^a+b:ℕ)+log₂ (a+2^b:ℕ)≤(1+ε)*((a:ℝ)+b) := by
  have small := (Real.isLittleO_logb_id_atTop (b:=2)).bound (show 0<ε/4 by positivity)
  have along := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually small
  obtain ⟨N,bound⟩ := eventually_atTop.mp along
  refine ⟨max 1 N,fun a b size => ?_⟩
  have x := bound (a+b+1) (by omega)
  have one : (1:ℝ)≤(a:ℝ)+b := by exact_mod_cast (show 1≤a+b by omega)
  have lpos := Real.logb_nonneg (b:=2) (by norm_num) (show 1≤(a:ℝ)+b+1 by linarith)
  simp only [id_eq,Nat.cast_add,Nat.cast_one,Real.norm_eq_abs,abs_of_nonneg lpos,
    abs_of_nonneg (show 0≤(a:ℝ)+b+1 by linarith)] at x
  change log₂ ((a:ℝ)+b+1)≤ε/4*((a:ℝ)+b+1) at x
  obtain ⟨lo,hi⟩ := figure_log_dimension a b
  exact ⟨lo,by nlinarith only [hi,x,mul_le_mul_of_nonneg_left one positive.le]⟩

end
end Oddtown
