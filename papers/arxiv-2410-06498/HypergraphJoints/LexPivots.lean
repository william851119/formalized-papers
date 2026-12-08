import KKEntropy.FlatCountsBasis
import Mathlib.Data.Finsupp.Lex

namespace HypergraphJoints.PolynomialMethod
open Finset Module
open scoped Classical
noncomputable section
variable {I K : Type*} [LinearOrder I] [Fintype I] [Field K] (R : Submodule K (I→K))

/-- The coordinate rows selected by scanning from greatest to least.
A row is new precisely when some vector vanishes at all larger
coordinates and has a nonzero value here. -/
def pivots : Finset I := univ.filter fun i=>∃ f : R,f.val i≠0 ∧ ∀j,i<j → f.val j=0

theorem mem_pivots (i : I) : i∈pivots R ↔ ∃ f : R,f.val i≠0 ∧ ∀j,i<j → f.val j=0 := by
  simp [pivots]

private theorem last_nonzero {A : Type*} [LinearOrder A] [Fintype A] (f : A→K) {a : A} (nz : f a≠0) :
    ∃ j : A, f j ≠ 0 ∧ (∀ i : A, j < i → f i = 0) := by
  let S := univ.filter fun i=>f i≠0
  have ne : S.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,nz⟩⟩
  refine ⟨S.max' ne,(mem_filter.mp (S.max'_mem ne)).2,?_⟩
  intro i hi
  by_contra bad
  exact hi.not_ge (le_max' S i (mem_filter.mpr ⟨mem_univ _,bad⟩))

theorem card_pivots : (pivots R).card=finrank K R := by
  let x (i : pivots R) := ((mem_pivots R i).mp i.prop).choose
  have pivot (i : pivots R) := ((mem_pivots R i).mp i.prop).choose_spec
  have indep : LinearIndependent K x := by
    apply Fintype.linearIndependent_iff.mpr
    intro c zero i
    by_contra nz
    obtain ⟨j,hj,above⟩ := last_nonzero c nz
    have van := congrArg (fun z : R=>z.val j.val) zero
    change ((∑ i,c i • x i : R):I→K) j.val=0 at van
    simp only [Submodule.coe_sum,SetLike.val_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at van
    rw [sum_eq_single j] at van
    · exact (mul_ne_zero hj (pivot j).1) van
    · intro b _ ne
      rcases lt_or_gt_of_ne ne with less|greater
      · exact mul_eq_zero_of_right _ ((pivot b).2 j.val less)
      · simp [above b greater]
    · simp
  let proj := LinearMap.pi (fun i : pivots R=>(LinearMap.proj i.val).comp R.subtype)
  have inj : Function.Injective proj := (injective_iff_map_eq_zero _).mpr (by
    intro f zero
    apply Subtype.ext
    funext i
    by_contra nz
    obtain ⟨j,hj,above⟩ := last_nonzero f.val nz
    let t : pivots R := ⟨j,(mem_pivots R j).mpr ⟨f,hj,above⟩⟩
    exact hj (congrFun zero t))
  refine le_antisymm (by simpa only [Fintype.card_coe] using indep.fintype_card_le_finrank) ?_
  simpa only [finrank_fintype_fun_eq_card,Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective inj

end
end HypergraphJoints.PolynomialMethod
