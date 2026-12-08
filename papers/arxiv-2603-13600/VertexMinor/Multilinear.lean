import VertexMinor.Gram
import VertexMinor.QuadraticBound

namespace VertexMinor
open Matrix Finset EvenDegeneracy.Random
open scoped Matrix Classical Kronecker
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Coefficients of a multilinear polynomial of degree at most two over the binary field.
A pair belongs to the support precisely when its monomial has nonzero coefficient. -/
structure QuadraticCoefficients (I : Type*) where
  constantTerm : Bit
  linearTerms : I→Bit
  quadraticTerms : Finset (Pair I)

namespace QuadraticCoefficients
def eval (Q : QuadraticCoefficients I) (x : I→Bit) : Bit :=
  (∑ e∈Q.quadraticTerms,x e.val.out.1*x e.val.out.2) + (x ⬝ᵥ Q.linearTerms+Q.constantTerm)

def coef₂ (Q : QuadraticCoefficients I) := (maskGraph Q.quadraticTerms).adjMatrix Bit

private theorem pure_polar (S : Finset (Pair I)) :
    HasPolar (fun x=>∑e∈S,x e.val.out.1*x e.val.out.2) ((maskGraph S).adjMatrix Bit) := by
  intro x y
  let M : Matrix Unit Unit Bit := 1
  have sym : M.IsSymm := Matrix.isSymm_one
  have h := gram_polar M sym S (fun z=>x z.1) (fun z=>y z.1)
  simpa [gramBit,M,dotProduct,mulVec,kroneckerMap_apply,Fintype.sum_prod_type,Pi.add_apply] using h

theorem hasPolar (Q : QuadraticCoefficients I) : HasPolar Q.eval Q.coef₂ :=
  polar_plus_affine (pure_polar Q.quadraticTerms) Q.linearTerms Q.constantTerm

/-- Lemma 2.1 for the actual constant, linear and unordered-pair coefficients. -/
theorem lemma2_1 (Q : QuadraticCoefficients I) {p : ℝ} (hp : 0≤p) (hq : p≤1) :
    |bias p hp hq Q.eval| ≤ (1-2*(pStar p)^2)^(Q.coef₂.rank/6) :=
  VertexMinor.lemma2_1 hp hq Q.eval Q.coef₂ Q.hasPolar

end QuadraticCoefficients
end
end VertexMinor
