import TightJoints.SetTheory.CoordinateJoints
import TightJoints.SetTheory.ConstructionsRainbow

namespace TightJoints.SetTheory
open Varieties Curves Finset Module
open scoped Classical
noncomputable section
variable {r : ℕ}

/-- Constants valid uniformly for every number δ of redundant elements. -/
def ProjectedAdmissible (k m : Fin r→ℕ) (C : ℝ) : Prop :=
  0≤C ∧ ∀ (δ : ℕ) (V : Type) [DecidableEq V] (J : Finset (Finset V)) (F : Fin r→Finset (Finset V)),
    JointSystem k m δ J F → (J.card:ℝ)^(order m-1) ≤ C^(order m-1)*faceProduct m F

/-- Unweighted joints of varieties as in Theorem 1.5(a). The labels allow
the finite multisets of the paper, and each point itself is counted once. -/
def GeometricAdmissible (k m : Fin r→ℕ) (C : ℝ) : Prop :=
  0≤C ∧ ∀ (K : Type) [Field K] (P L : Type) [Fintype P] [Fintype L]
    (point : P→Point (dimension k m) K) (_ : Function.Injective point)
    (W : L→Variety K (dimension k m)) (color : L→Fin r) (_ : ∀l,(W l).dim=k (color l))
    (marks : P→Finset L), (∀p, IsJoint W (point p) (marks p)) →
    (∀p i,((marks p).filter (fun l => color l=i)).card=m i) →
    (Fintype.card P:ℝ)^(order m-1) ≤ C^(order m-1)*
      ∏i,((∑l∈univ.filter (fun l => color l=i),(W l).degree:ℕ):ℝ)^(m i)

theorem admissible_of_projected {k m : Fin r→ℕ} {C : ℝ} (h : ProjectedAdmissible k m C) :
    Admissible k m C := ⟨h.1,h.2 0⟩

theorem projected_of_geometric {k m : Fin r→ℕ} {C : ℝ}
    (hd : 0<dimension k m) (hk : ∀i,0<k i) (hm : ∀i,0<m i) (h : GeometricAdmissible k m C) :
    ProjectedAdmissible k m C := by
  refine ⟨h.1,?_⟩
  intro δ V _ A F sys
  obtain ⟨M⟩ := realize_infinite (K:=ℚ) hd hk hm sys
  have bound := h.2 ℚ A (FlatModel.Label F) M.point M.distinct M.algebraic Sigma.fst
    M.algebraic_dim M.marks M.algebraic_joint M.color_count
  have sumDegree (i : Fin r) : (∑ l∈univ.filter (fun l : FlatModel.Label F => l.1=i),(M.algebraic l).degree)=(F i).card := by
    rw [sum_filter]
    simp only [FlatModel.algebraic_degree,Fintype.sum_sigma]
    simp
    rw [sum_eq_single i]
    · simp
    · intro j _ ne; simp [ne]
    · simp
  simpa only [sumDegree,Fintype.card_coe,faceProduct] using bound

def genericConstant (k m : Fin r→ℕ) : ℝ := sInf {C | Admissible k m C}
def projectedConstant (k m : Fin r→ℕ) : ℝ := sInf {C | ProjectedAdmissible k m C}
def geometricConstant (k m : Fin r→ℕ) : ℝ := sInf {C | GeometricAdmissible k m C}

theorem constant_chain {k m : Fin r→ℕ} (hd : 0<dimension k m) (hk : ∀i,0<k i) (hm : ∀i,0<m i)
    (exists_bound : ∃C,GeometricAdmissible k m C) :
    genericConstant k m≤projectedConstant k m ∧ projectedConstant k m≤geometricConstant k m := by
  obtain ⟨C,h⟩ := exists_bound
  exact ⟨csInf_le_csInf ⟨0,fun _ hx => hx.1⟩ ⟨C,projected_of_geometric hd hk hm h⟩
    (fun _ h => admissible_of_projected h),csInf_le_csInf ⟨0,fun _ hx => hx.1⟩ ⟨C,h⟩
    (fun _ h => projected_of_geometric hd hk hm h)⟩

/-- Conjecture 7.5, on the domain where the exponent 1/(s−1) is defined. -/
def Conjecture7_5 : Prop := ∀ (r : ℕ) (k m : Fin r→ℕ), (∀ i,0<k i) → (∀ i,0<m i) →
  2≤order m → genericConstant k m=geometricConstant k m

end
end TightJoints.SetTheory
