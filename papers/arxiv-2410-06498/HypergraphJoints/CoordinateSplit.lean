import HypergraphJoints.ComplementCover
import KKEntropy.FlatCountsChange
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Lex

namespace HypergraphJoints.PolynomialMethod
open KKEntropy.Questions.FlatCounts.Jets Kakeya Finset
open scoped Classical
noncomputable section

/-- The transverse coordinates come first in the coefficient slice. -/
def splitIndex (k : ℕ) : (m : ℕ)→Fin (k+m) ≃ Fin m ⊕ Fin k
  | 0 => {
    toFun := Sum.inr
    invFun := Sum.elim Fin.elim0 id
    left_inv := fun _=>rfl
    right_inv := fun x=>by cases x with | inl i => exact i.elim0 | inr j => rfl }
  | m+1 => {
    toFun := Fin.cases (.inl 0) (fun j=>(splitIndex k m j).map Fin.succ id)
    invFun := Sum.elim (Fin.cases 0 (fun i=>((splitIndex k m).symm (.inl i)).succ))
      (fun i=>((splitIndex k m).symm (.inr i)).succ)
    left_inv := fun j=>by
      refine Fin.cases (by rfl) (fun i=>?_) j
      simp only [Fin.cases_succ]
      cases h : splitIndex k m i with
      | inl z =>
        change ((splitIndex k m).symm (.inl z)).succ=i.succ
        rw [←h,Equiv.symm_apply_apply]
      | inr z =>
        change ((splitIndex k m).symm (.inr z)).succ=i.succ
        rw [←h,Equiv.symm_apply_apply]
    right_inv := fun j=>by
      cases j with
      | inl a => refine Fin.cases (by rfl) (fun i=>?_) a; simp
      | inr b => simp }

theorem coordinates_at {k m : ℕ} {A : Type*} (x : Fin m→A) (y : Fin k→A) (j : Fin (k+m)) :
    coordinates x y j=Sum.elim x y (splitIndex k m j) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    refine Fin.cases (by rfl) (fun i=>?_) j
    rw [coordinates,Fin.cons_succ,ih]
    change _=Sum.elim x y ((splitIndex k m i).map Fin.succ id)
    cases splitIndex k m i <;> rfl

theorem exponent_at {k m : ℕ} (x : Fin m→ℕ) (y : Exponent k) (j : Fin (k+m)) :
    exponent x y j=Sum.elim x y (splitIndex k m j) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    refine Fin.cases (by simp [exponent,splitIndex]) (fun i=>?_) j
    rw [exponent,Finsupp.cons_succ,ih]
    change _=Sum.elim x y ((splitIndex k m i).map Fin.succ id)
    cases splitIndex k m i <;> rfl

end
end HypergraphJoints.PolynomialMethod

namespace HypergraphJoints.Pattern
open PolynomialMethod KKEntropy.Questions.FlatCounts.Jets Kakeya Finset
open scoped Classical
noncomputable section
variable {d r : ℕ} (H : Pattern d r) (e : H.Edge)

def acrossOrder : Fin (H.vertices e).card ≃o ↥(H.vertices e) := (H.vertices e).orderIsoOfFin rfl
def alongOrder : Fin (H.dim e.1) ≃o ↥(H.mask (.inl e)) := (H.mask (.inl e)).orderIsoOfFin (H.maskSize e)

def sumCoordinate : Fin (H.vertices e).card ⊕ Fin (H.dim e.1) ≃ Fin d :=
  ((H.acrossOrder e).toEquiv.sumCongr ((H.alongOrder e).toEquiv.trans
    (Equiv.subtypeEquivRight (fun j=>show j∈(H.vertices e)ᶜ ↔ j∉H.vertices e from mem_compl)))).trans
      (Equiv.sumCompl (·∈H.vertices e))

def place : Fin (H.dim e.1+(H.vertices e).card) ≃ Fin d :=
  (splitIndex ..).trans (H.sumCoordinate e)

theorem coords_at_across {A : Type*} (x : Fin (H.vertices e).card→A) (y : Fin (H.dim e.1)→A)
    (i : Fin (H.vertices e).card) :
    coordinates x y ((H.place e).symm (H.acrossOrder e i).val)=x i := by
  rw [coordinates_at]
  have eq : splitIndex _ _ ((H.place e).symm (H.acrossOrder e i).val)=.inl i :=
    (H.sumCoordinate e).injective ((H.place e).apply_symm_apply _)
  rw [eq]; rfl

theorem coords_at_along {A : Type*} (x : Fin (H.vertices e).card→A) (y : Fin (H.dim e.1)→A)
    (i : Fin (H.dim e.1)) :
    coordinates x y ((H.place e).symm (H.alongOrder e i).val)=y i := by
  rw [coordinates_at]
  have eq : splitIndex _ _ ((H.place e).symm (H.alongOrder e i).val)=.inr i :=
    (H.sumCoordinate e).injective ((H.place e).apply_symm_apply _)
  rw [eq]; rfl

def joinExponent (x : Fin (H.vertices e).card→ℕ) (y : Exponent (H.dim e.1)) : Exponent d :=
  Finsupp.equivMapDomain (H.place e) (exponent x y)

theorem join_across (x : Fin (H.vertices e).card→ℕ) (y : Exponent (H.dim e.1)) (j : Fin (H.vertices e).card) :
    H.joinExponent e x y (H.acrossOrder e j).val=x j := by
  change _=Sum.elim x y (.inl j)
  rw [joinExponent,Finsupp.equivMapDomain_apply,exponent_at]
  apply congrArg (Sum.elim x y)
  apply (H.sumCoordinate e).injective
  exact (H.place e).apply_symm_apply _

theorem join_along (x : Fin (H.vertices e).card→ℕ) (y : Exponent (H.dim e.1)) (j : Fin (H.dim e.1)) :
    H.joinExponent e x y (H.alongOrder e j).val=y j := by
  change _=Sum.elim x y (.inr j)
  rw [joinExponent,Finsupp.equivMapDomain_apply,exponent_at]
  apply congrArg (Sum.elim x y)
  apply (H.sumCoordinate e).injective
  exact (H.place e).apply_symm_apply _

def transversePart (a : Exponent d) (j : Fin (H.vertices e).card) := a (H.acrossOrder e j).val
def alongPart (a : Exponent d) : Exponent (H.dim e.1) :=
  Finsupp.equivFunOnFinite.symm (fun j=>a (H.alongOrder e j).val)

theorem join_parts (a : Exponent d) : H.joinExponent e (H.transversePart e a) (H.alongPart e a)=a := by
  ext j
  obtain ⟨z,rfl⟩ := (H.sumCoordinate e).surjective j
  cases z with
  | inl i => exact H.join_across e _ _ i
  | inr i => exact H.join_along e _ _ i

theorem join_degree (x : Fin (H.vertices e).card→ℕ) (y : Exponent (H.dim e.1)) :
    (H.joinExponent e x y).degree=(∑i,x i)+y.degree := by
  rw [joinExponent,reindex_degree,exponent_degree]

theorem join_lex (x : Fin (H.vertices e).card→ℕ) {a b : Exponent (H.dim e.1)} (larger : toLex a<toLex b) :
    toLex (H.joinExponent e x a)<toLex (H.joinExponent e x b) := by
  obtain ⟨j,earlier,strict⟩ := Finsupp.Lex.lt_iff.mp larger
  apply Finsupp.Lex.lt_iff.mpr
  refine ⟨(H.alongOrder e j).val,?_,?_⟩
  · intro i hi
    obtain ⟨z,rfl⟩ := (H.sumCoordinate e).surjective i
    cases z with
    | inl t => exact (H.join_across e x a t).trans (H.join_across e x b t).symm
    | inr t =>
      change (H.alongOrder e t).val<(H.alongOrder e j).val at hi
      change H.joinExponent e x a (H.alongOrder e t).val=H.joinExponent e x b (H.alongOrder e t).val
      rw [join_along,join_along]
      exact earlier t ((H.alongOrder e).lt_iff_lt.mp hi)
  · change H.joinExponent e x a (H.alongOrder e j).val<H.joinExponent e x b (H.alongOrder e j).val
    rwa [join_along,join_along]

end
end HypergraphJoints.Pattern
