import KKEntropy.FlatCountsAmbientChart
import KKEntropy.FlatCountsJoint
import KKEntropy.FlatCountsEstimates

namespace KKEntropy.Questions.ThreeFlatConfiguration
open FlatCounts FlatCounts.Jets Kakeya MvPolynomial Module Finset
open scoped Classical
noncomputable section
variable {P L : Type} [Fintype P] [Nonempty P] [DecidableEq P] {r : ℕ}
    (C : ThreeFlatConfiguration P L r) (d : L→ℕ)
    (rank : ∀l,finrank ℝ (C.flat l).direction=d l) (total : ∀p,(∑i,d (C.pick p i))=r)

/-- The linear tests are coefficients in the concatenated basis at a joint.
Their ambient degree is bounded by the degree of the input polynomial. -/
def blockTest (n : ℕ) (p : P) (u : ∀i,Exponent (d (C.pick p i))) : Space ℝ r n →ₗ[ℝ] ℝ :=
  ((lcoeff (R:=ℝ) (full (fun i => d (C.pick p i)) u)).comp
    (C.inBlocks d rank p (total p)).toLinearMap).comp (restrictSupport ℝ _).subtype

include total in
theorem ambient_spanning (tag : P→ℕ) (a : P→ℤ) (n : ℕ) :
    (n+r).choose r≤∑p,Balance.mass (counts C.pick d (C.flatCoordinate d rank) tag n) a p := by
  classical
  apply dimension_of_detection C.pick d (C.flatCoordinate d rank) tag a (C.blockTest d rank total n)
  intro f nz
  have nonzero : f.val≠0 := fun eq => nz (Subtype.ext eq)
  obtain ⟨p,t,_,live,prior⟩ := earliest C.point tag a f.val (degree f) nonzero
  let k := fun i => d (C.pick p i)
  let g := C.inBlocks d rank p (total p) f.val
  have low : Vanishes t 0 g := (C.inBlocks_origin d rank p (total p) f.val t).mpr
    (by simpa only [before_self] using prior p)
  have high : ¬Vanishes (t+1) 0 g := fun h =>
    live ((C.inBlocks_origin d rank p (total p) f.val (t+1)).mp h)
  unfold Vanishes at high
  push Not at high
  obtain ⟨b,lt,found⟩ := high
  have order : b.degree=t := by
    have hd : ¬b.degree<t := fun small => found (low b small)
    omega
  let u (i : Fin 3) : Exponent (k i) := Finsupp.equivFunOnFinite.symm (fun j => b ⟨i,j⟩)
  have eq : full k u=b := by ext z; rfl
  have det : coeff (full k u) g ≠ 0 := by
    rw [eq]
    simpa only [eval_hasse,shift_zero] using found
  let x (i : Fin 3) := C.flatCoordinate d rank (C.pick p i)
  let label (i : Fin 3) (q : sites C.pick (C.pick p i)) := tag q.val
  let handicap (i : Fin 3) (q : sites C.pick (C.pick p i)) := a q.val
  let here := site C.pick p
  have earlier (i) (q : sites C.pick (C.pick p i)) :
      Vanishes (before (label i) (handicap i) (here i) (full k u).degree q)
        (onBlock k i (x i q - x i (here i))) g := by
    rw [eq,order]
    apply (C.inBlocks_vanishes d rank p (total p) f.val _ _).mpr
    rw [C.ambientChart_site]
    exact prior q.val
  have bound : g.totalDegree≤n := (C.inBlocks_degree d rank p (total p) f.val).trans (degree f)
  obtain ⟨v,chosen,detected⟩ := select_at_joint k x label handicap here u g n bound det earlier
  exact ⟨p,v,chosen,detected⟩

end
end KKEntropy.Questions.ThreeFlatConfiguration

namespace KKEntropy.Questions.FlatCounts
open Finset Function
open scoped Classical

/-- The ambient polynomial lemma at the actual marked flats, with one
coordinate system per flat and a common ordering of all joints. -/
theorem polynomial_spanning {r : ℕ} (D : Fin 3→ℕ) (positive : ∀i,0<D i)
    (sumDims : D 0+D 1+D 2=r) : Spanning r D := by
  intro P L _ _ _ _ _ C d rank dims
  have total (p) : (∑ i,d (C.pick p i))=r := by simp only [dims,Fin.sum_univ_three,sumDims]
  have pos (p i) : 0<d (C.pick p i) := (dims p i).symm ▸ positive i
  let tag (p : P) := ((Fintype.equivFin P) p).val
  refine ⟨fun p => C.pick_injective d rank p (total p) (pos p),C.flatCoordinate d rank,
    C.flatCoordinate_inj d rank,tag,Fin.val_injective.comp (Fintype.equivFin P).injective,?_⟩
  intro n a
  exact C.ambient_spanning d rank total tag a n

end KKEntropy.Questions.FlatCounts
