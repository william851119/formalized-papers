import TightJoints.Varieties.IncidenceCurves
import TightJoints.MultiplicityConstants
import TightJoints.SetTheory.BlowupRatio

namespace TightJoints.Varieties
open Curves SetTheory Finset Module
open scoped Classical
noncomputable section

def markedCount {P L : Type*} [Fintype P] (marks : P→Finset L) (l : L) : ℕ :=
  (univ.filter (fun p=>l∈marks p)).card

/-- Corollary 6.8 for nonempty configurations, with the source's selected
incidence count and its average of the powered importances. -/
def PrintedCorollary6_8 : Prop :=
  ∀ (r d : ℕ) (k m : Fin r→ℕ), d=dimension k m → (∀i,0<k i) → (∀i,0<m i) → 1<order m →
    ∀ (K : Type) [Field K] (P L : Type) [Fintype P] [Nonempty P] [Fintype L]
      (point : P→Point d K) (_ : Function.Injective point)
      (W : L→Variety K d) (kind : L→Fin r) (_ : ∀l,(W l).dim=k (kind l))
      (marks : P→Finset L), (∀p,IsJoint W (point p) (marks p)) →
      (∀p i,((marks p).filter (fun l => kind l=i)).card=m i) →
      (∑p, (∏l∈marks p,(markedCount marks l:ℝ))^(((order m:ℝ)-1)⁻¹))/(Fintype.card P:ℝ) ≤
      (((d.factorial:ℝ)*Fintype.card P)/(∏i,((k i).factorial:ℝ)^(m i)))^(((order m:ℝ)-1)⁻¹)

namespace Incidence
def exponent (l : Fin 2) : ℕ := if l=0 then 1 else 3
def curves (l : Fin 2) := graph (exponent l) (by unfold exponent; split <;> simp)
def root : Fin 3→ℚ := ![-1,0,1]
def site (p : Fin 3) : Point 2 ℚ := ![root p,root p]

theorem sites_distinct : Function.Injective site := by
  intro i j eq
  have h : root i=root j := congrFun eq 0
  fin_cases i <;> fin_cases j <;> norm_num [root] at *

private def direction (t : ℚ) (l : Fin 2) : Point 2 ℚ :=
  ![1,(exponent l:ℚ)*t^(exponent l-1)]

private theorem independent (p : Fin 3) : LinearIndependent ℚ (direction (root p)) := by
  rw [Fintype.linearIndependent_iff]
  intro a h j
  have x := congrFun h 0
  have y := congrFun h 1
  simp [Fin.sum_univ_two,direction,exponent] at x y
  fin_cases p <;> fin_cases j <;> norm_num [root] at x y ⊢ <;> linarith

private def basisIndex :
    (Σ l : ↥(univ : Finset (Fin 2)),Fin (curves l.val).dim) ≃ Fin 2 where
  toFun z := z.1.val
  invFun l := ⟨⟨l,mem_univ l⟩,(0 : Fin 1)⟩
  left_inv := by
    rintro ⟨⟨l,h⟩,j⟩
    have eq : (0 : Fin 1)=j := Subsingleton.elim _ _
    exact congrArg (Sigma.mk (⟨l,h⟩ : ↥(univ : Finset (Fin 2)))) eq
  right_inv := fun _=>rfl

theorem site_joint (p : Fin 3) : IsJoint curves (site p) univ := by
  let B := basisOfPiSpaceOfLinearIndependent (independent p)
  refine ⟨B.reindex basisIndex.symm,?_⟩
  intro l
  have v : (root p)^(exponent l.val)=root p := by
    obtain ⟨l,hl⟩:=l
    fin_cases p <;> fin_cases l <;> norm_num [root,exponent]
  have onV : (curves l.val).On (site p) := by
    simpa only [curves,site,v] using graph_on (exponent l.val) _ (root p)
  refine ⟨onV,graph_smooth _ _ _ onV,?_⟩
  intro j
  rw [Basis.reindex_apply,Equiv.symm_symm]
  change B l.val ∈ _
  rw [show ⇑B=direction (root p) from coe_basisOfPiSpaceOfLinearIndependent _]
  simpa only [curves,site,direction,v] using graph_tangent (exponent l.val) _ (root p)

/-- These three points comprise the entire joint set of the two curves. -/
theorem all_joints (p : Point 2 ℚ) : IsJoint curves p univ ↔ ∃ i,site i=p := by
  constructor
  · rintro ⟨_,basis⟩
    have equation (l : Fin 2) : p 1=(p 0)^(exponent l) := by
      obtain ⟨onV,_,_⟩ := basis (⟨l,mem_univ _⟩ : ↥(univ : Finset (Fin 2)))
      let f : Ambient 2 ℚ := MvPolynomial.X 1 - MvPolynomial.X 0 ^ exponent l
      have h : f∈(curves l).ideal := by
        change restrictCurve (exponent l) f=0
        simp [restrictCurve,coords,f]
      simpa [f,sub_eq_zero] using onV f h
    have e1 : p 1=p 0 := by simpa [exponent] using equation 0
    have e3 : p 1=(p 0)^3 := by simpa [exponent] using equation 1
    have zero : p 0*(p 0-1)*(p 0+1)=0 := by nlinarith only [e1,e3]
    have roots : ∃i,root i=p 0 := by
      rcases mul_eq_zero.mp zero with v|v
      · rcases mul_eq_zero.mp v with u|u
        · exact ⟨1,by simpa [root] using u.symm⟩
        · exact ⟨2,by change 1=p 0; linarith⟩
      · exact ⟨0,by change -1=p 0; linarith⟩
    obtain ⟨i,hi⟩ := roots
    refine ⟨i,?_⟩
    funext j
    fin_cases j
    · exact hi
    · exact hi.trans e1.symm
  · rintro ⟨i,rfl⟩; exact site_joint i

/-- The line y=x and cubic y=x³ at x=−1, 0, 1. Each of the three
joints uses both curves, so its importance is 9. The proposed bound is 6. -/
theorem not_printedCorollary6_8 : ¬PrintedCorollary6_8 := by
  intro printed
  have bad := printed 2 2 (fun _=>1) (fun _=>1) (by decide) (by decide) (by decide) (by decide)
    ℚ (Fin 3) (Fin 2) site sites_distinct curves id (fun _=>rfl) (fun _=>univ) site_joint
    (by decide)
  norm_num [markedCount,order,Nat.factorial] at bad

end Incidence
end
end TightJoints.Varieties
