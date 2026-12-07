import ConvexHoles.TowerRational
import Mathlib.RingTheory.AdjoinRoot

namespace ConvexHoles.Tower
open Polynomial
noncomputable section

/-- Each chosen split branch gives an embedding of the function field
into the Laurent expansion field and sends its coordinate to the
explicit unit series. -/
structure SplitEvaluations (k : ℕ) {K : Type} [Field K] (x : K) where
  atBranch (b : Branch k) : K →+* FractionRing Series
  coordinate (b : Branch k) : atBranch b x =
    algebraMap Series (FractionRing Series) (localCoordinate b k le_rfl).val

def firstEvaluations : SplitEvaluations 0 (RatFunc.X : RatFunc (ZMod 2)) where
  atBranch b := rationalAt b.1
  coordinate b := rationalAt_X _

def stepPolynomial {K : Type} [Field K] (x : K) : K[X] :=
  X^2+X-C (x^3)

private abbrev seriesInField := algebraMap Series (FractionRing Series)

/-- Roots at the split places extend through the defining
Artin–Schreier quotient. Irreducibility makes the quotient the next field. -/
def extendEvaluations {K : Type} [Field K] {k : ℕ} {x : K} (E : SplitEvaluations k x)
    [Fact (Irreducible (stepPolynomial x))] :
    SplitEvaluations (k+1) (AdjoinRoot.root (stepPolynomial x) /
      AdjoinRoot.of (stepPolynomial x) x) := by
  let old (b : Branch (k+1)) := E.atBranch (restrict b (Nat.le_succ k))
  let Z (b : Branch (k+1)) := liftRoot ((localCoordinate b k (Nat.le_succ k)).val^3)
    (b.2 (Fin.last k))
  have xval (b : Branch (k+1)) : old b x =
      seriesInField (localCoordinate b k (Nat.le_succ k)).val := by
    dsimp only [old]
    rw [E.coordinate,localCoordinate_restrict]
  have root (b : Branch (k+1)) : (stepPolynomial x).eval₂ (old b) (seriesInField (Z b))=0 := by
    have rel := (local_equations b (Nat.lt_succ_self k)).1
    simp only [stepPolynomial,eval₂_sub,eval₂_add,eval₂_pow,eval₂_X,eval₂_C,map_pow,xval]
    rw [sub_eq_zero,← map_pow,←map_add,←map_pow]
    exact congrArg seriesInField rel
  refine ⟨fun b => AdjoinRoot.lift (old b) (seriesInField (Z b)) (root b),?_⟩
  intro b
  have nonzero : (localCoordinate b k (Nat.le_succ k)).val≠0 := by
    intro eq
    have H := (localCoordinate b k (Nat.le_succ k)).property
    rw [eq,map_zero] at H
    exact (residue b k (Nat.le_succ k)).ne_zero H.symm
  have fieldnz : seriesInField (localCoordinate b k (Nat.le_succ k)).val ≠ 0 := by
    simpa only [seriesInField,map_zero] using
      (IsFractionRing.injective Series (FractionRing Series)).ne nonzero
  rw [map_div₀,AdjoinRoot.lift_root,AdjoinRoot.lift_of,xval,div_eq_iff fieldnz,←map_mul]
  exact congrArg seriesInField (local_equations b (Nat.lt_succ_self k)).2.symm

theorem extendEvaluations_base {K : Type} [Field K] {k : ℕ} {x : K} (E : SplitEvaluations k x)
    [Fact (Irreducible (stepPolynomial x))] (b : Branch (k+1)) (a : K) :
    (extendEvaluations E).atBranch b (AdjoinRoot.of (stepPolynomial x) a) =
      E.atBranch (restrict b (Nat.le_succ k)) a := by simp [extendEvaluations]

theorem extendEvaluations_root {K : Type} [Field K] {k : ℕ} {x : K} (E : SplitEvaluations k x)
    [Fact (Irreducible (stepPolynomial x))] (b : Branch (k+1)) :
    (extendEvaluations E).atBranch b (AdjoinRoot.root (stepPolynomial x)) =
      seriesInField (liftRoot ((localCoordinate b k (Nat.le_succ k)).val^3) (b.2 (Fin.last k))) :=
  by simp [extendEvaluations]

end
end ConvexHoles.Tower
