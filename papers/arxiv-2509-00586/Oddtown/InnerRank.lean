import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Matrix.Block

namespace Oddtown
open Matrix
open scoped Kronecker Classical
noncomputable section
variable {R ι κ τ μ : Type*} [CommRing R]

/-- A matrix admits a factorization through r columns. -/
def FactorsThrough (A : Matrix ι κ R) (r : ℕ) : Prop :=
  ∃ X : Matrix ι (Fin r) R, ∃ Y : Matrix (Fin r) κ R, A=X*Y

theorem factorsThrough_mul [Fintype μ] (X : Matrix ι μ R) (Y : Matrix μ κ R) :
    FactorsThrough (X*Y) (Fintype.card μ) := by
  let e := (Fintype.equivFin μ).symm
  exact ⟨X.submatrix id e,Y.submatrix e id,(submatrix_mul_equiv X Y id e id).symm⟩

theorem FactorsThrough.mono {A : Matrix ι κ R} {r s : ℕ} (h : FactorsThrough A r) (le : r≤s) :
    FactorsThrough A s := by
  induction le with
  | refl => exact h
  | step _ ih =>
    obtain ⟨X,Y,rfl⟩ := ih
    refine ⟨fun i => Fin.cases 0 (X i),fun j k => Fin.cases 0 (fun h => Y h k) j,?_⟩
    ext i k
    simp [Matrix.mul_apply,Fin.sum_univ_succ]

theorem factorsThrough_width [Fintype κ] (A : Matrix ι κ R) :
    FactorsThrough A (Fintype.card κ) := by
  classical
  simpa using factorsThrough_mul A (1 : Matrix κ κ R)

/-- Definition 2.1. The minimum inner dimension of a matrix factorization. -/
def innerRank [Fintype κ] (A : Matrix ι κ R) : ℕ :=
  Nat.find (show ∃ r, FactorsThrough A r from ⟨_,factorsThrough_width A⟩)

theorem factorsThrough_innerRank [Fintype κ] (A : Matrix ι κ R) :
    FactorsThrough A (innerRank A) := Nat.find_spec _

theorem factorsThrough_iff [Fintype κ] {A : Matrix ι κ R} {r : ℕ} :
    FactorsThrough A r ↔ innerRank A≤r :=
  ⟨fun h => Nat.find_min' _ h,fun le => (factorsThrough_innerRank A).mono le⟩

theorem innerRank_width [Fintype κ] (A : Matrix ι κ R) : innerRank A ≤ Fintype.card κ :=
  factorsThrough_iff.mp (factorsThrough_width A)

theorem FactorsThrough.transpose {A : Matrix ι κ R} {r : ℕ} (h : FactorsThrough A r) :
    FactorsThrough A.transpose r := by
  obtain ⟨X,Y,rfl⟩ := h
  exact ⟨Y.transpose,X.transpose,Matrix.transpose_mul ..⟩

/-- Proposition 2.2(i). -/
theorem innerRank_transpose [Fintype ι] [Fintype κ] (A : Matrix ι κ R) :
    innerRank A.transpose=innerRank A := by
  exact Nat.le_antisymm (factorsThrough_iff.mp (factorsThrough_innerRank A).transpose)
    (factorsThrough_iff.mp (factorsThrough_innerRank A.transpose).transpose)

/-- Proposition 2.2(ii). -/
theorem innerRank_mul [Fintype κ] [Fintype τ] (A : Matrix ι κ R) (B : Matrix κ τ R) :
    innerRank (A*B) ≤ min (innerRank A) (innerRank B) := by
  obtain ⟨X,Y,xy⟩ := factorsThrough_innerRank A
  obtain ⟨U,V,uv⟩ := factorsThrough_innerRank B
  exact le_min (factorsThrough_iff.mp ⟨X,Y*B,by rw [←Matrix.mul_assoc,←xy]⟩)
    (factorsThrough_iff.mp ⟨A*U,V,by rw [Matrix.mul_assoc,←uv]⟩)

/-- Proposition 2.2(iii). -/
theorem innerRank_kronecker [Fintype κ] [Fintype τ] (A : Matrix ι κ R) (B : Matrix μ τ R) :
    innerRank (A ⊗ₖ B) ≤ innerRank A * innerRank B := by
  obtain ⟨X,Y,xy⟩ := factorsThrough_innerRank A
  obtain ⟨U,V,uv⟩ := factorsThrough_innerRank B
  have h := factorsThrough_mul (X ⊗ₖ U) (Y ⊗ₖ V)
  rw [←Matrix.mul_kronecker_mul,←xy,←uv] at h
  simpa only [Fintype.card_prod,Fintype.card_fin] using factorsThrough_iff.mp h

/-- Proposition 2.2(iv). Blocks may have different row and column counts. -/
theorem innerRank_blockDiagonal {β : Type*} [Fintype β] [DecidableEq β] {i k : β→Type*}
    [∀ b,Fintype (k b)] (A : ∀ b,Matrix (i b) (k b) R) :
    innerRank (Matrix.blockDiagonal' A) ≤ ∑ b, innerRank (A b) := by
  choose X Y h using fun b => factorsThrough_innerRank (A b)
  have step := factorsThrough_mul (Matrix.blockDiagonal' X) (Matrix.blockDiagonal' Y)
  rw [← Matrix.blockDiagonal'_mul,show (fun b => X b * Y b)=A from funext (fun b => (h b).symm)] at step
  simpa only [Fintype.card_sigma,Fintype.card_fin] using factorsThrough_iff.mp step

end
end Oddtown
