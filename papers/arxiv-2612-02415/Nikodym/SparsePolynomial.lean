import Nikodym.ParameterKernel
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex

/-! The polynomial for sparse matchings in the proof of Lemma 2.2. -/

namespace Nikodym
open MvPolynomial
noncomputable section
variable {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E] {d : ℕ}

private def qdiff {R : Type*} [CommRing R] (q : ℕ) (x : R) : R := x^q-x

private def planeForm {R : Type*} [CommRing R] (φ : K →+* R) (x y : R) : R :=
  qdiff (Fintype.card K) y * ∏ t : K, qdiff (Fintype.card K) (x + φ t * y)

private theorem map_planeForm {R S : Type*} [CommRing R] [CommRing S] (φ : K →+* R)
    (ψ : R →+* S) (x y : R) : ψ (planeForm φ x y) = planeForm (ψ.comp φ) (ψ x) (ψ y) := by
  simp [planeForm, qdiff]

private theorem planeForm_line {R : Type*} [CommRing R] (φ : K →+* R) (a b u v : K) (T : R) :
    planeForm φ (φ a + T * φ u) (φ b + T * φ v) = 0 := by
  classical
  have diff (s : K) : qdiff (Fintype.card K) (φ s) = 0 := by
    rw [qdiff, ← map_pow, FiniteField.pow_card, sub_self]
  by_cases hv : v = 0
  · simp [planeForm, hv, diff]
  · let s := -u / v
    have hs : u + s*v = 0 := by simp [s, hv]
    unfold planeForm
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ s)
    have expand : φ a + T * φ u + φ s * (φ b + T * φ v) = φ (a+s*b) + T * φ (u+s*v) := by
      simp only [map_add, map_mul]
      ring
    rw [expand, hs, map_zero, mul_zero, add_zero, diff]

def sparsePolynomial (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E]
    (ij : Fin 2 → Fin d) : GridPolynomial E d :=
  planeForm (MvPolynomial.C.comp (algebraMap K E)) (X (ij 0)) (X (ij 1))

theorem sparsePolynomial_degree (ij : Fin 2 → Fin d) :
    (sparsePolynomial K E ij).totalDegree ≤ (Fintype.card K)^2 + Fintype.card K := by
  let q := Fintype.card K
  have hq : 1 ≤ q := Fintype.card_pos
  have hdeg (x : GridPolynomial E d) (hx : x.totalDegree ≤ 1) : (qdiff q x).totalDegree ≤ q := by
    apply (totalDegree_sub ..).trans (max_le ?_ (hx.trans hq))
    exact (totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left q hx)
  unfold sparsePolynomial planeForm
  apply (totalDegree_mul _ _).trans
  have hx : (qdiff q (X (ij 1)) : GridPolynomial E d).totalDegree ≤ q := hdeg _ (by simp)
  have hterm (t : K) : (qdiff q (X (ij 0) + C (algebraMap K E t) * X (ij 1)) : GridPolynomial E d).totalDegree ≤ q :=
    hdeg _ ((totalDegree_add ..).trans (max_le (by simp) ((totalDegree_mul ..).trans (by simp))))
  have he := (totalDegree_finset_prod _ _).trans (Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hterm t)
  apply (Nat.add_le_add hx he).trans
  simp [q, pow_two, Nat.add_comm]

/-- For distinct coordinates the product has exactly the degree claimed in the sparse construction. -/
theorem sparsePolynomial_degree_eq (ij : Fin 2 → Fin d) (hij : ij 0 ≠ ij 1) :
    (sparsePolynomial K E ij).totalDegree = (Fintype.card K)^2 + Fintype.card K := by
  classical
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  let y := qdiff q (X (ij 1) : GridPolynomial E d)
  let f (t : K) := qdiff q (X (ij 0) + C (algebraMap K E t)*X (ij 1) : GridPolynomial E d)
  have xdeg : (qdiff q (Polynomial.X : Polynomial E)).natDegree = q := by
    rw [qdiff, Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simpa using hq), Polynomial.natDegree_X_pow]
  have deg_of_axis (g : GridPolynomial E d) (v : Fin d → E)
      (h : lineRestriction 0 v g = qdiff q Polynomial.X) (ub : g.totalDegree ≤ q) : g.totalDegree = q := by
    exact le_antisymm ub (xdeg ▸ h ▸ natDegree_lineRestriction_le (0 : Fin d → E) v g)
  have ub (g : GridPolynomial E d) (hg : g.totalDegree ≤ 1) : (qdiff q g).totalDegree ≤ q := by
    apply (totalDegree_sub ..).trans (max_le ?_ (hg.trans hq.le))
    exact (totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left q hg)
  have hy : y.totalDegree = q := deg_of_axis y (fun _ => 1) (by simp [y, lineRestriction, qdiff]) (ub _ (by simp))
  have hf (t : K) : (f t).totalDegree = q := by
    apply deg_of_axis _ (Pi.single (ij 0) 1)
    · simp [f, qdiff, lineRestriction, Pi.single_eq_of_ne hij.symm]
    · apply ub
      exact (totalDegree_add ..).trans (max_le (by simp) ((totalDegree_mul ..).trans (by simp)))
  have nz {g : GridPolynomial E d} (h : g.totalDegree = q) : g ≠ 0 := fun hg => by simp [hg] at h; omega
  let m := MonomialOrder.degLex (σ := Fin d)
  change (y * ∏ t, f t).totalDegree = q^2+q
  rw [← degree_degLexDegree, MonomialOrder.degree_mul (m := m) (nz hy)
    (Finset.prod_ne_zero_iff.mpr fun i _ => nz (hf i)), MonomialOrder.degree_prod (m := m) (fun i _ => nz (hf i)),
    map_add, map_sum, degree_degLexDegree]
  simp [m, degree_degLexDegree, hy, hf, q, pow_two, Nat.add_comm]

theorem sparsePolynomial_on_line (ij : Fin 2 → Fin d) (p v : Fin d → K) :
    lineRestriction (liftPoint E p) (liftPoint E v) (sparsePolynomial K E ij) = 0 := by
  let φ := Polynomial.C.comp (algebraMap K E)
  have hφ : (lineRestriction (liftPoint E p) (liftPoint E v)).comp (MvPolynomial.C.comp (algebraMap K E)) = φ := by
    ext t
    simp [lineRestriction, φ]
  rw [sparsePolynomial, map_planeForm, hφ]
  simpa only [lineRestriction, eval₂Hom_X', liftPoint, φ, RingHom.comp_apply]
    using planeForm_line φ (p (ij 0)) (p (ij 1)) (v (ij 0)) (v (ij 1)) Polynomial.X

private theorem generic_planeForm_ne_zero :
    sparsePolynomial K E (id : Fin 2 → Fin 2) ≠ 0 := by
  classical
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hX : qdiff q (Polynomial.X : Polynomial E) ≠ 0 := by
    intro hz
    have eq := congrArg Polynomial.natDegree (sub_eq_zero.mp hz)
    simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at eq
    omega
  let at_axis (i : Fin 2) : GridPolynomial E 2 →+* Polynomial E :=
    eval₂Hom Polynomial.C (fun j => if j=i then Polynomial.X else 0)
  have hy : qdiff q (X (1 : Fin 2) : GridPolynomial E 2) ≠ 0 := by
    intro z
    apply hX
    simpa [at_axis, qdiff] using congrArg (at_axis 1) z
  have hs (t : K) : qdiff q (X (0 : Fin 2) + C (algebraMap K E t) * X (1 : Fin 2) : GridPolynomial E 2) ≠ 0 := by
    intro z
    apply hX
    simpa [at_axis, qdiff] using congrArg (at_axis 0) z
  exact mul_ne_zero hy (Finset.prod_ne_zero_iff.mpr (fun t _ => hs t))

theorem sparsePolynomial_nonvanishing (V : Set (Fin d → E)) (ij : Fin 2 → Fin d)
    (independent : AlgebraicIndependent E (fun b : Fin 2 =>
      Ideal.Quotient.mk (vanishingIdeal V) (X (ij b)))) :
    ∃ x ∈ V, eval x (sparsePolynomial K E ij) ≠ 0 := by
  by_contra! h
  have hmem := mem_vanishingIdeal.mpr h
  let π := Ideal.Quotient.mkₐ E (vanishingIdeal V)
  let ψ := aeval (R := E) (fun b : Fin 2 => π (X (ij b)))
  have eq : ψ (sparsePolynomial K E (id : Fin 2 → Fin 2)) = π (sparsePolynomial K E ij) := by
    unfold sparsePolynomial planeForm qdiff
    simp [ψ, π, aeval_def]
    rfl
  apply generic_planeForm_ne_zero (K := K) (E := E)
  apply (algebraicIndependent_iff_injective_aeval.mp independent)
  exact eq.trans ((Ideal.Quotient.eq_zero_iff_mem.mpr hmem).trans (map_zero ψ).symm)

/-- Any k up to the transcendence degree of the coordinate domain can be obtained
by choosing k of the original coordinate functions. -/
theorem exists_independent_coordinates (I : Ideal (GridPolynomial E d)) [I.IsPrime] (k : ℕ)
    (hdim : ↑k ≤ Algebra.trdeg E (GridPolynomial E d ⧸ I)) :
    ∃ ij : Fin k → Fin d, AlgebraicIndependent E (fun b : Fin k => Ideal.Quotient.mk I (X (ij b))) := by
  classical
  let A := GridPolynomial E d ⧸ I
  let x : Fin d → A := fun i => Ideal.Quotient.mk I (X i)
  have hπ : aeval (R := E) x = Ideal.Quotient.mkₐ E I := by
    ext i
    simp [x]
    rfl
  have htop : Algebra.adjoin E (Set.range x) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, hπ, AlgHom.range_eq_top]
    exact Ideal.Quotient.mk_surjective
  haveI : Algebra.IsAlgebraic (Algebra.adjoin E (Set.range x)) A := by
    constructor
    intro a
    let u : Algebra.adjoin E (Set.range x) := ⟨a, by rw [htop]; trivial⟩
    exact isAlgebraic_algebraMap u
  obtain ⟨T, ht, hT⟩ := exists_isTranscendenceBasis_subset (R := E) (Set.range x)
  letI := ((Set.finite_range x).subset ht).fintype
  have hc : k ≤ Fintype.card T := by
    have h : ↑k ≤ Cardinal.mk T := hT.cardinalMk_eq_trdeg.symm ▸ hdim
    rw [Cardinal.mk_fintype] at h
    exact_mod_cast h
  let j : Fin k ↪ T := (Fin.castLEEmb hc).trans (Fintype.equivFin T).symm.toEmbedding
  choose ij hij using fun b : Fin k => ht (j b).property
  refine ⟨ij, ?_⟩
  have he : (fun b : Fin k => x (ij b)) = (Subtype.val : T → A) ∘ j := funext hij
  change AlgebraicIndependent E (fun b : Fin k => x (ij b))
  rw [he]
  exact hT.1.comp j j.injective

theorem exists_two_independent_coordinates (I : Ideal (GridPolynomial E d)) [I.IsPrime]
    (hdim : 2 ≤ Algebra.trdeg E (GridPolynomial E d ⧸ I)) :
    ∃ ij : Fin 2 → Fin d, AlgebraicIndependent E (fun b : Fin 2 => Ideal.Quotient.mk I (X (ij b))) :=
  exists_independent_coordinates I 2 (by simpa using hdim)

/-- The sparse case's polynomial exists for every irreducible coordinate domain
of dimension at least two, independently of the size of the selected matching. -/
theorem sparse_line_polynomial (V : Set (Fin d → E)) [(vanishingIdeal V).IsPrime]
    (hdim : 2 ≤ Algebra.trdeg E (GridPolynomial E d ⧸ vanishingIdeal V)) :
    ∃ f : GridPolynomial E d, f.totalDegree ≤ Fintype.card K ^ 2 + Fintype.card K ∧
      (∃ x ∈ V, eval x f ≠ 0) ∧ ∀ p v : Fin d → K, lineRestriction (liftPoint E p) (liftPoint E v) f = 0 := by
  obtain ⟨ij, hi⟩ := exists_two_independent_coordinates (vanishingIdeal V) hdim
  exact ⟨sparsePolynomial K E ij, sparsePolynomial_degree ij, sparsePolynomial_nonvanishing V ij hi,
    sparsePolynomial_on_line ij⟩

end
end Nikodym
