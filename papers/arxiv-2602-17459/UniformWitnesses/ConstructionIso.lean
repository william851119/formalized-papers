import UniformWitnesses.NonStar
import UniformWitnesses.ManyCenters
import Mathlib.Logic.Equiv.Fintype

namespace UniformWitnesses.Construction
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def Isomorphic (F G : Finset (Finset V)) : Prop :=
  ∃ e : Equiv.Perm V, ∀ X, X∈F ↔ X.map e.toEmbedding∈G

theorem incidence_invariant {F G : Finset (Finset V)} (e : Equiv.Perm V)
    (mapF : ∀ X, X∈F ↔ X.map e.toEmbedding∈G) (v : V) :
    (F.filter (v∈·)).card=(G.filter (e v∈·)).card := by
  apply card_equiv (Equiv.finsetCongr e)
  intro X
  simp only [mem_filter,Equiv.finsetCongr_apply,mapF X,mem_map_equiv,Equiv.symm_apply_apply]

private theorem distinct_degree {F G : Finset (Finset V)} (v : V) (b : ℕ)
    (big : b<(F.filter (v∈·)).card) (small : ∀ i, (G.filter (i∈·)).card≤b) :
    ¬Isomorphic F G := by
  rintro ⟨e,he⟩
  exact big.not_ge ((incidence_invariant e he v).le.trans (small _))

set_option maxRecDepth 16000 in
/-- Three admissible choices of m in §3.1 have different maximum vertex
degrees at the same n, d and s. -/
theorem section3_1_nonisomorphic :
    let A := twoFamily (0:Fin 10) 1 {2,3} 3 2
    let B := twoFamily (0:Fin 10) 1 {2,3,4} 3 2
    let C := twoFamily (0:Fin 10) 1 {2,3,4,5} 3 2
    ¬Isomorphic A B ∧ ¬Isomorphic A C ∧ ¬Isomorphic B C := by
  intro A B C
  have a : (A.filter (1∈·)).card=78 := by decide +kernel
  have b : (B.filter (1∈·)).card=68 := by decide +kernel
  have ub : ∀ v, (B.filter (v∈·)).card≤68 := by decide +kernel
  have uc : ∀ v, (C.filter (v∈·)).card≤56 := by decide +kernel
  exact ⟨distinct_degree 1 68 (by omega) ub,distinct_degree 1 56 (by omega) uc,
    distinct_degree 1 56 (by omega) uc⟩

end
end UniformWitnesses.Construction
