import Oddtown.FigureBounds
import Oddtown.SharpSum

namespace Oddtown
open Matrix Finset
open scoped Classical
noncomputable section

/-- The suggested strengthening of Lemma 3.3 with an absolute
coefficient η. Existence of a positive such η is open. -/
def UniformMatrixImprovement (η : ℝ) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime], 3≤p → ∀ {I J : Type} [Fintype I] [Fintype J]
    (M : Matrix I J (ZMod p)), (∀ i j, M i j=0 ∨ M i j=1) →
    Function.Injective M → Function.Injective M.col →
    36*log₂ p≤M.rank → (M.rank:ℝ)≤3*log₂ (Fintype.card J) →
    (1+η)*(log₂ (Fintype.card I)-2)≤M.rank

theorem uniform_incidence_estimate {η : ℝ} (improved : UniformMatrixImprovement η)
    {p n : ℕ} [Fact p.Prime] (odd : 3≤p) (G : Finset (Finset (Fin n))) :
    36*log₂ p≤componentDim p G → (componentDim p G:ℝ)≤3*log₂ (columnCount G) →
      (1+η)*(log₂ G.card-2)≤componentDim p G := by
  let M : Matrix G (Fin n) (ZMod p) := fun A => indicator (ZMod p) A.val
  let C := univ.image (column G)
  let q (i : Fin n) : C := ⟨column G i,mem_image_of_mem _ (mem_univ i)⟩
  have orig (c : C) : ∃ i, column G i=c.val := by
    obtain ⟨i,_,hi⟩ := mem_image.mp c.property
    exact ⟨i,hi⟩
  let repr (c : C) := (orig c).choose
  have rep (c : C) : column G (repr c)=c.val := (orig c).choose_spec
  let N := M.submatrix id repr
  have recover (A : G) (i : Fin n) : N A (q i)=M A i := by
    have iff := Finset.ext_iff.mp (rep (q i)) A.val
    change A.val∈column G (repr (q i)) ↔ A.val∈column G i at iff
    simp only [column,mem_filter,A.property,true_and] at iff
    simp [N,M,indicator,iff]
  have eq : N.submatrix id q=M := by ext A i; exact recover A i
  have ranks : N.rank=componentDim p G := by
    have h : N.rank=M.rank := le_antisymm (M.rank_submatrix_le id repr)
      (eq ▸ N.rank_submatrix_le id q)
    rw [h,rank_eq_finrank_span_row]
    rfl
  intro lower upper
  rw [←ranks] at lower upper ⊢
  have binary (A : G) (c : C) : N A c=0 ∨ N A c=1 := by
    by_cases hi : repr c∈A.val <;> simp [N,M,indicator,hi]
  have rows : Function.Injective N := by
    intro A B h
    apply Subtype.ext
    ext i
    have same := congrFun h (q i)
    rw [recover,recover] at same
    by_cases ha : i∈A.val <;> by_cases hb : i∈B.val <;> simp_all [M,indicator]
  have cols : Function.Injective N.col := by
    intro c c' h
    apply Subtype.ext
    rw [←rep c,←rep c']
    ext A
    simp only [column,mem_filter]
    refine and_congr_right fun ha => ?_
    have same := congrFun h (⟨A,ha⟩ : G)
    change indicator (ZMod p) A (repr c)=indicator (ZMod p) A (repr c') at same
    by_cases hc : repr c∈A <;> by_cases hc' : repr c'∈A <;> simp_all [indicator]
  have upper' : (N.rank:ℝ)≤3*log₂ (Fintype.card C) := by
    simpa only [Fintype.card_coe,columnCount,C] using upper
  simpa only [Fintype.card_coe] using improved odd N binary rows cols lower upper'

end
end Oddtown
