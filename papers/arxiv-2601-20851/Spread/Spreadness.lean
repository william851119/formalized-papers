import Kakeya.HasseFormula
import Kakeya.IndexCounts
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace Spread
open MvPolynomial Matrix
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] {r : ℕ}

/-- Definition 3.1, in affine coordinates on the flat. Each point is listed once. -/
def PointsSpread (p : ι → Fin r → F) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀<n → ∀ f : MvPolynomial (Fin r) F,
    (f.totalDegree:ℝ)<(1-ε)*(Fintype.card ι:ℝ)^(1/(r:ℝ))*n →
    (∀ i, Kakeya.Vanishes n (p i) f) → f=0

/-- For fixed jet order n+1 and polynomial degree at most D. -/
def UniqueJets (p : ι → Fin r → F) (n D : ℕ) : Prop :=
  ∀ f : MvPolynomial (Fin r) F, f.totalDegree≤D → (∀ i,Kakeya.Vanishes (n+1) (p i) f) → f=0

abbrev Indices (r D : ℕ) := ↥(Kakeya.boundedExponents r D)

/-- The row is a derivative index i, and the column is a monomial index m. -/
def jetEntry {R : Type*} [CommSemiring R] (x : Fin r → R) (i m : Fin r →₀ ℕ) : R :=
  (∏ k, ((m k).choose (i k):R)) * ∏ k, (x k)^(m k-i k)

def jetMatrix (p : ι → Fin r → F) (n D : ℕ) : Matrix (ι × Indices r n) (Indices r D) F :=
  fun a m ↦ jetEntry (p a.1) a.2.val m.val

theorem eval_hasse_monomial (p : Fin r → F) (i m : Fin r →₀ ℕ) (c : F) :
    eval p (Kakeya.hasse i (monomial m c))=jetEntry p i m*c := by
  rw [Kakeya.hasse_monomial_index,eval_monomial,Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp only [Finsupp.tsub_apply,jetEntry]
  ring

private def assemble (c : Indices r D → F) : MvPolynomial (Fin r) F :=
  ∑ m, monomial m.val (c m)

private theorem coeff_assemble (c : Indices r D → F) (m : Indices r D) :
    coeff m.val (assemble c)=c m := by
  classical
  simp [assemble,coeff_sum,coeff_monomial]

private theorem assemble_coeff (f : MvPolynomial (Fin r) F) (hf : f.totalDegree≤D) :
    assemble (fun m : Indices r D ↦ coeff m.val f)=f := by
  classical
  ext i
  by_cases hi : i ∈ Kakeya.boundedExponents r D
  · exact coeff_assemble _ ⟨i,hi⟩
  · have hzero : coeff i f=0 := by
      by_contra hz
      exact hi (Kakeya.mem_boundedExponents.mpr ((le_totalDegree (mem_support_iff.mpr hz)).trans hf))
    rw [hzero]
    simp only [assemble,coeff_sum,coeff_monomial]
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg (show j.val≠i from fun eq ↦ hi (eq ▸ j.property))]

private theorem assemble_degree (c : Indices r D → F) : (assemble c).totalDegree≤D := by
  apply totalDegree_finsetSum_le
  intro m _
  exact (totalDegree_monomial_le ..).trans (Kakeya.mem_boundedExponents.mp m.property)

omit [Fintype ι] in
private theorem mulVec_eq_jet (p : ι → Fin r → F) (n D : ℕ) (c : Indices r D → F)
    (a : ι × Indices r n) : ((jetMatrix p n D) *ᵥ c) a =
      eval (p a.1) (Kakeya.hasse a.2.val (assemble c)) := by
  simp [assemble,map_sum,eval_hasse_monomial,Matrix.mulVec,dotProduct,jetMatrix]

omit [Fintype ι] in
/-- The matrix has full column rank precisely when all the point jets determine
a polynomial of degree at most D. -/
theorem uniqueJets_iff_injective (p : ι → Fin r → F) (n D : ℕ) :
    UniqueJets p n D ↔ Function.Injective (jetMatrix p n D).mulVec := by
  change _ ↔ Function.Injective (jetMatrix p n D).mulVecLin
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h c zero
    have z := h (assemble c) (assemble_degree c) (by
      intro k i hi
      let a : ι × Indices r n := (k,⟨i,Kakeya.mem_boundedExponents.mpr (by omega)⟩)
      exact (mulVec_eq_jet p n D c a).symm.trans (congrFun zero a))
    funext m
    rw [← coeff_assemble c m,z,coeff_zero]; rfl
  · intro h f hf vanish
    let c : Indices r D → F := fun m ↦ coeff m.val f
    have eq : assemble c=f := assemble_coeff f hf
    have vz : (jetMatrix p n D).mulVecLin c=0 := by
      funext a
      rw [Matrix.mulVecLin_apply,mulVec_eq_jet,eq]
      exact vanish a.1 a.2.val (Nat.lt_succ_of_le (Kakeya.mem_boundedExponents.mp a.2.property))
    have cz := h c vz
    rw [← eq,cz]
    simp [assemble]

theorem PointsSpread.of_jet_implication {E : Type*} [Field E] {p : ι → Fin r → F}
    (hp : PointsSpread p) (x : ι → Fin r → E)
    (preserves : ∀ m D, UniqueJets p m D → UniqueJets x m D) : PointsSpread x := by
  intro ε hε
  obtain ⟨n₀,h⟩ := hp ε hε
  refine ⟨n₀,fun n hn f small van ↦ ?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  apply preserves m f.totalDegree ?_ f le_rfl van
  intro g deg vg
  exact h _ hn g ((show (g.totalDegree:ℝ)≤f.totalDegree by exact_mod_cast deg).trans_lt small) vg

end
end Spread
