import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Logic.Equiv.Fin.Basic

namespace AlmostNets
open Polynomial
open scoped Classical
noncomputable section

abbrev Poly (q : ℕ) := Polynomial (ZMod q)

/-- The finite list of polynomials of degree strictly below k, including zero at k=0. -/
def boundedPolys (q k : ℕ) [NeZero q] : Finset (Poly q) :=
  letI := Fintype.ofEquiv (Fin k → ZMod q) (degreeLTEquiv (ZMod q) k).symm.toEquiv
  Finset.univ.map (Function.Embedding.subtype (fun p : Poly q => p ∈ degreeLT (ZMod q) k))

@[simp] theorem mem_boundedPolys {q k : ℕ} [NeZero q] {f : Poly q} :
    f ∈ boundedPolys q k ↔ f.degree < k := by
  simp [boundedPolys,Polynomial.mem_degreeLT]

theorem boundedPolys_card (q k : ℕ) [NeZero q] : (boundedPolys q k).card = q^k := by
  letI := Fintype.ofEquiv (Fin k → ZMod q) (degreeLTEquiv (ZMod q) k).symm.toEquiv
  simp only [boundedPolys,Finset.card_map,Finset.card_univ]
  rw [Fintype.card_congr (degreeLTEquiv (ZMod q) k).toEquiv,Fintype.card_fun,
    Fintype.card_fin,ZMod.card]

/-- Coefficients at degrees below k, regarded as a polynomial of degree < k. -/
def lowPart {R : Type*} [Semiring R] (k : ℕ) (f : R[X]) : degreeLT R k :=
  (degreeLTEquiv R k).symm (fun i => f.coeff i)

def highPart {R : Type*} [Ring R] (k : ℕ) (f : R[X]) : R[X] := f-lowPart k f

theorem lowPart_coeff {R : Type*} [Semiring R] (k : ℕ) (f : R[X]) {i : ℕ} (hi : i<k) :
    (lowPart k f : R[X]).coeff i = f.coeff i :=
  congrFun ((degreeLTEquiv R k).apply_symm_apply (fun i => f.coeff i)) ⟨i,hi⟩

theorem highPart_coeff {R : Type*} [Ring R] (k : ℕ) (f : R[X]) (i : ℕ) :
    (highPart k f).coeff i = if i<k then 0 else f.coeff i := by
  rw [highPart,coeff_sub]
  split_ifs with h
  · rw [lowPart_coeff _ _ h,sub_self]
  · have leki : k ≤ i := Nat.le_of_not_gt h
    have lb : (k : WithBot ℕ) ≤ (i : WithBot ℕ) := by exact_mod_cast leki
    have zero : (lowPart k f : R[X]).coeff i = 0 := coeff_eq_zero_of_degree_lt
      ((mem_degreeLT.mp (lowPart k f).property).trans_le lb)
    rw [zero,sub_zero]

theorem highPart_degree_le {R : Type*} [Ring R] (k : ℕ) (f : R[X]) : (highPart k f).degree≤f.degree := by
  apply (Polynomial.degree_le_iff_coeff_zero _ _).mpr
  intro i hi
  rw [highPart_coeff,coeff_eq_zero_of_degree_lt hi,ite_self]

theorem highPart_sub {R : Type*} [Ring R] (k : ℕ) (f : R[X]) :
    (f-highPart k f).degree < k := by simpa [highPart] using mem_degreeLT.mp (lowPart k f).property

end
end AlmostNets
