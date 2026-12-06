import Nikodym.LineRestriction

/-! The Hilbert-function criterion for a polynomial vanishing on the matching lines. -/

namespace Nikodym
open MvPolynomial
open scoped Classical
noncomputable section
variable {E K : Type*} [Field E] [Field K] [Fintype K] [Algebra K E] {d : ℕ}

def vanishingIdeal (V : Set (Fin d → E)) : Ideal (GridPolynomial E d) :=
  ⨅ p : V, RingHom.ker (eval p.val)

theorem mem_vanishingIdeal {V : Set (Fin d → E)} {f : GridPolynomial E d} :
    f ∈ vanishingIdeal V ↔ ∀ p ∈ V, eval p f = 0 := by
  simp [vanishingIdeal, RingHom.mem_ker]

def liftPoint (E : Type*) [Field E] [Algebra K E] (p : Fin d → K) : Fin d → E :=
  fun i => algebraMap K E (p i)

omit [Fintype K] in
theorem lift_linePoint (p v : Fin d → K) (t : K) :
    liftPoint E (linePoint p v t) = linePoint (liftPoint E p) (liftPoint E v) (algebraMap K E t) := by
  funext i
  simp [liftPoint, linePoint]

omit [Fintype K] in
/-- On a nonconstant line through rational data, a rational point has rational parameter. -/
theorem rational_parameter {p v x : Fin d → K} (hv : v ≠ 0) {t : E}
    (hx : liftPoint E x = linePoint (liftPoint E p) (liftPoint E v) t) :
    ∃ s : K, algebraMap K E s = t ∧ linePoint p v s = x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hi0 : v i ≠ 0 := hi
  let s := (x i - p i) / v i
  have hi' := congrFun hx i
  have hs : algebraMap K E s = t := by
    change (algebraMap K E) ((x i - p i) / v i) = t
    rw [map_div₀, map_sub, div_eq_iff ((map_ne_zero (algebraMap K E)).mpr hi0)]
    change algebraMap K E (x i) = algebraMap K E (p i) + t * algebraMap K E (v i) at hi'
    rw [hi', add_sub_cancel_left]
  refine ⟨s, hs, ?_⟩
  have eqv := (lift_linePoint (E := E) p v s).trans (hs ▸ hx.symm)
  funext j
  exact (algebraMap K E).injective (congrFun eqv j)

/-- Each assigned line is parametrized with the distinguished point as parameter zero. -/
structure MatchingIn (V : Set (Fin d → E)) (P : Finset (Fin d → K)) where
  direction : P → Fin d → K
  nonzero : ∀ p, direction p ≠ 0
  contained : ∀ p t, linePoint (liftPoint E p.val) (liftPoint E (direction p)) t ∈ V
  isolated : ∀ p t, linePoint p.val (direction p) t ∈ P → t = 0

private theorem finite_jet_tuple (I : Ideal (GridPolynomial E d)) (S : Finset (Fin d → K)) (n : ℕ) :
    Module.Finite E (∀ p : S, GridPolynomial E d ⧸ localJetIdeal I (liftPoint E p.val) n) := by
  let D := Fintype.card K * (n-1) + (Fintype.card K-1)*d
  let L : boundedClasses I D →ₗ[E] _ := LinearMap.pi fun p : S =>
    (Ideal.Quotient.factorₐ E (show I ≤ localJetIdeal I (liftPoint E p.val) n from le_sup_right)).toLinearMap.comp
      (boundedClasses I D).subtype
  haveI : Module.Finite E (boundedClasses I D) := by unfold boundedClasses; infer_instance
  exact Module.Finite.of_surjective L (bounded_classes_jet_surjective I S n)

theorem exists_bounded_jet_kernel (I : Ideal (GridPolynomial E d)) (S : Finset (Fin d → K))
    (D n : ℕ) (hdim : (∑ p ∈ S, hilbertSamuelNat I (liftPoint E p) n) < hilbertFunctionNat I D) :
    ∃ f : GridPolynomial E d, f.totalDegree ≤ D ∧ f ∉ I ∧
      ∀ p ∈ S, f ∈ localJetIdeal I (liftPoint E p) n := by
  let Q (p : S) := GridPolynomial E d ⧸ localJetIdeal I (liftPoint E p.val) n
  let L : boundedClasses I D →ₗ[E] (∀ p : S, Q p) := LinearMap.pi fun p =>
    (Ideal.Quotient.factorₐ E (show I ≤ localJetIdeal I (liftPoint E p.val) n from le_sup_right)).toLinearMap.comp
      (boundedClasses I D).subtype
  haveI : Module.Finite E (∀ p : S, Q p) := finite_jet_tuple I S n
  haveI (p : S) : Module.Finite E (Q p) :=
    Module.Finite.of_surjective (LinearMap.proj p : (∀ p : S, Q p) →ₗ[E] Q p) (LinearMap.proj_surjective p)
  have hni : ¬ Function.Injective L := by
    intro hinj
    have h := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi_fintype] at h
    rw [← Finset.sum_coe_sort S] at hdim
    exact (not_le_of_gt hdim) h
  obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hni
  let z := x - y
  have hz : z ≠ 0 := sub_ne_zero.mpr hne
  have hzL : L z = 0 := by simp [z, hxy]
  obtain ⟨f, df, hf⟩ := z.property
  change Ideal.Quotient.mk I f = z.val at hf
  refine ⟨f, (mem_restrictTotalDegree _ _ _).mp df, ?_, ?_⟩
  · intro fin
    exact hz (Subtype.ext (hf.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr fin)))
  · intro p hp
    have eq := congrFun hzL ⟨p,hp⟩
    change Ideal.Quotient.factorₐ E (show I ≤ localJetIdeal I (liftPoint E p) n from le_sup_right) z.val = 0 at eq
    rw [← hf] at eq
    exact Ideal.Quotient.eq_zero_iff_mem.mp eq

theorem lineRestriction_vanish_of_jets [Infinite E] (V : Set (Fin d → E))
    (P : Finset (Fin d → K)) (M : MatchingIn V P) (p : P) (n : ℕ) (hn : 0 < n)
    (f : GridPolynomial E d) (df : f.totalDegree < (Fintype.card K - 1)*n)
    (jets : ∀ x ∉ P, liftPoint E x ∈ V → f ∈ localJetIdeal (vanishingIdeal V) (liftPoint E x) n) :
    lineRestriction (liftPoint E p.val) (liftPoint E (M.direction p)) f = 0 := by
  let R := lineRestriction (liftPoint E p.val) (liftPoint E (M.direction p))
  let emb : K ↪ E := ⟨algebraMap K E, (algebraMap K E).injective⟩
  let T := (Finset.univ.erase (0:K)).map emb
  have cT : T.card = Fintype.card K - 1 := by simp [T]
  apply eq_zero_of_jet_roots T n hn
  · rw [cT]
    exact (natDegree_lineRestriction_le _ _ _).trans_lt df
  intro t ht
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ht
  have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
  let x := linePoint p.val (M.direction p) s
  have hx : x ∉ P := fun h => hs0 (M.isolated p s h)
  have hxV : liftPoint E x ∈ V := by rw [show liftPoint E x = _ from lift_linePoint ..]; exact M.contained p _
  obtain ⟨g, hg, h, hh, hgf⟩ := Submodule.mem_sup.mp (jets x hx hxV)
  have hhR : R h = 0 := by
    apply Polynomial.funext
    intro u
    rw [Polynomial.eval_zero]
    exact (eval_lineRestriction _ _ h u).trans ((mem_vanishingIdeal.mp hh) _ (M.contained p u))
  rw [← hgf, map_add]
  change _ ∣ R g + R h
  rw [hhR, add_zero]
  apply line_jet_dvd
  exact lift_linePoint (E := E) p.val (M.direction p) s ▸ hg

/-- Lemma 2.5. A strict dimension surplus gives a nonzero class vanishing along every line. -/
theorem polynomial_from_hilbert_inequality [Infinite E] (V : Set (Fin d → E)) (P : Finset (Fin d → K))
    (M : MatchingIn V P) (n : ℕ) (hn : 0 < n)
    (hdim : (∑ x : Fin d → K with x ∉ P ∧ liftPoint E x ∈ V,
      hilbertSamuelNat (vanishingIdeal V) (liftPoint E x) n) <
      hilbertFunctionNat (vanishingIdeal V) ((Fintype.card K - 1) * n - 1)) :
    ∃ f : GridPolynomial E d, f.totalDegree < (Fintype.card K - 1)*n ∧
      (∃ x ∈ V, eval x f ≠ 0) ∧ ∀ p : P, lineRestriction (liftPoint E p.val) (liftPoint E (M.direction p)) f = 0 := by
  obtain ⟨f, df, hnI, jets⟩ := exists_bounded_jet_kernel _ _ _ _ hdim
  have hq : 1 < Fintype.card K := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hpos : 0 < (Fintype.card K - 1) * n := Nat.mul_pos (by omega) hn
  have dlt : f.totalDegree < (Fintype.card K - 1) * n := by omega
  refine ⟨f, dlt, ?_, fun p => lineRestriction_vanish_of_jets V P M p n hn f dlt ?_⟩
  · simpa [mem_vanishingIdeal] using hnI
  · exact fun x hx hxV => jets x (by simp [hx, hxV])

/-- The criterion with the manuscript's integer-valued functions and pointwise vanishing
on the entire geometric lines. -/
theorem polynomial_from_hilbert_inequality_int [Infinite E] (V : Set (Fin d → E)) (P : Finset (Fin d → K))
    (M : MatchingIn V P) (n : ℕ) (hn : 0 < n)
    (hdim : (∑ x : Fin d → K with x ∉ P ∧ liftPoint E x ∈ V,
      hilbertSamuel (vanishingIdeal V) (liftPoint E x) n) <
      hilbertFunction (vanishingIdeal V) (((Fintype.card K - 1) * n - 1 : ℕ) : ℤ)) :
    ∃ f : GridPolynomial E d, f.totalDegree < (Fintype.card K - 1)*n ∧
      (∃ x ∈ V, eval x f ≠ 0) ∧
      ∀ (p : P) (t : E), eval (linePoint (liftPoint E p.val) (liftPoint E (M.direction p)) t) f = 0 := by
  simp only [hilbertSamuel, hilbertFunction, Int.natCast_pos.mpr hn, Int.natCast_nonneg,
    if_pos, Int.toNat_natCast] at hdim
  obtain ⟨f, df, nf, hl⟩ := polynomial_from_hilbert_inequality V P M n hn (by exact_mod_cast hdim)
  refine ⟨f, df, nf, fun p t => ?_⟩
  rw [← eval_lineRestriction, hl p, Polynomial.eval_zero]

end
end Nikodym
