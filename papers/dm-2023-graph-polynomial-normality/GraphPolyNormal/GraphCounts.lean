import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Real.Basic

namespace GraphPolyNormal
open Finset Polynomial SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

def independentSets (S : Finset V) := S.powerset.filter (fun U : Finset V=>G.IsIndepSet U)

variable {G} in
@[simp] theorem mem_independentSets {S A : Finset V} :
    A∈independentSets G S ↔ A⊆S ∧ G.IsIndepSet A := by simp [independentSets]

def indepOn (S : Finset V) : ℝ[X] := ∑U∈independentSets G S,X^U.card

theorem indepOn_coeff (S : Finset V) (k : ℕ) :
    (indepOn G S).coeff k = ((independentSets G S).filter (fun U=>U.card=k)).card := by
  simp [indepOn,finsetSum_coeff,coeff_X_pow,eq_comm]

variable [Fintype V]

def independencePolynomial := indepOn G univ
def cliquePolynomial := independencePolynomial Gᶜ

theorem independence_coeff (k : ℕ) :
    (independencePolynomial G).coeff k=(G.indepSetFinset k).card := by
  rw [independencePolynomial,indepOn_coeff]
  congr 2
  ext U
  simp [isNIndepSet_iff]

theorem clique_coeff (k : ℕ) : (cliquePolynomial G).coeff k=(G.cliqueFinset k).card := by
  rw [cliquePolynomial,independence_coeff]
  congr 2
  ext U
  simp

theorem independence_zero : (independencePolynomial G).coeff 0=1 := by
  rw [independencePolynomial,indepOn_coeff]
  have eq : ((independentSets G univ).filter (fun U=>U.card=0))={∅} := by
    ext U
    simp only [mem_filter,mem_independentSets,subset_univ,true_and,card_eq_zero,mem_singleton]
    grind [show G.IsIndepSet (↑(∅:Finset V)) from by simp [IsIndepSet]]
  rw [eq]; simp

theorem independence_one : (independencePolynomial G).coeff 1=Fintype.card V := by
  rw [independencePolynomial,indepOn_coeff]
  have eq : ((independentSets G univ).filter (fun U=>U.card=1))=(univ:Finset V).powersetCard 1 := by
    ext U
    simp only [mem_filter,mem_independentSets,subset_univ,true_and,mem_powersetCard,and_iff_right_iff_imp]
    rintro h
    obtain ⟨v,rfl⟩ := card_eq_one.mp h
    simp [IsIndepSet]
  simp [eq]

theorem independence_degree : (independencePolynomial G).natDegree=G.indepNum := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [independence_coeff]
    have off : G.indepSetFinset k=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro U mem
      obtain ⟨ind,size⟩ := mem_indepSetFinset_iff.mp mem
      exact (not_le_of_gt hk) (size ▸ ind.card_le_indepNum)
    simp [off]
  · apply le_natDegree_of_ne_zero
    rw [independence_coeff]
    obtain ⟨U,hU⟩ := exists_isNIndepSet_indepNum (G:=G)
    exact_mod_cast card_ne_zero.mpr ⟨U,mem_indepSetFinset_iff.mpr hU⟩

/-- A vertex of the line graph is an actual unordered edge. Independence
means that no two of the chosen edges share an endpoint. -/
def matchingPolynomial : ℝ[X] := independencePolynomial G.lineGraph

def matchingNumber := G.lineGraph.indepNum

theorem matching_zero : (matchingPolynomial G).coeff 0=1 := independence_zero _

theorem matching_one : (matchingPolynomial G).coeff 1=G.edgeFinset.card := by
  rw [matchingPolynomial,independence_one,edgeFinset_card]

theorem matching_degree : (matchingPolynomial G).natDegree=matchingNumber G := independence_degree _

end
end GraphPolyNormal
