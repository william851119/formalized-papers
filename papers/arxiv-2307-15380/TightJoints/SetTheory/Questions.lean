import TightJoints.SetTheory.ProjectionMinimum
import TightJoints.SetTheory.SixSets

namespace TightJoints.SetTheory
open KKEntropy KKEntropy.Questions KKEntropy.Joints Finset
open scoped Classical
noncomputable section

/-- A family with J marked joints using at most L geometric lines. -/
def Possible (K : Type*) [Field K] (d J L : ℕ) : Prop :=
  Nonempty (Configuration K (Fin J) (Fin L) d)

/-- Example 4.7 realizes six distinct real four-dimensional joints using
the twelve line labels of the projected partial shadow. -/
theorem example4_7 : Possible ℝ 4 6 12 := by
  let A := (univ : Finset (Fin 6)).powersetCard 5
  let H := (univ : Finset (Fin 6)).powersetCard 4\({{0,1,2,3},{0,1,4,5},{2,3,4,5}} : Finset (Finset (Fin 6)))
  have h : PartialShadow A H 4 := by unfold PartialShadow; decide
  obtain ⟨M,good⟩ := partial_marking (k:=1) (d:=4) (by decide)
    (fun P hP => (mem_powersetCard.mp hP).2) (fun E hE => (mem_powersetCard.mp (mem_sdiff.mp hE).1).2) h
  let C := projectedConfiguration (by decide : 0<4) M good
  let p := Fintype.equivFinOfCardEq (α:=↥A) (n:=6) (by rw [Fintype.card_coe]; decide)
  let l := Fintype.equivFinOfCardEq (α:=↥H) (n:=12) (by rw [Fintype.card_coe]; decide)
  refine ⟨{
    point := C.point ∘ p.symm
    distinct := C.distinct.comp p.symm.injective
    base := C.base ∘ l.symm
    direction := C.direction ∘ l.symm
    pick := fun j i => l (C.pick (p.symm j) i)
    incident := fun j i => by simpa using C.incident (p.symm j) i
    independent := fun j => by simpa using C.independent (p.symm j) }⟩

/-- Question 7.3 with minimization over projections: some projected system
attains the optimum among all geometric line configurations. -/
def Question7_3 (K : Type*) [Field K] (d J : ℕ) : Prop :=
  ∃ δ, Possible K d J (partialMinimum (d+δ) J δ) ∧
    ∀L,Possible K d J L → partialMinimum (d+δ) J δ≤L

/-- The displayed maximum in Question 7.3 cannot equal the geometric
minimum in Example 4.7, already at dimension four and six joints. -/
theorem maximum_not_geometric_minimum :
    (∀δ,partialMinimum (4+δ) 6 δ≤partialMinimum 4 6 0) ∧
    Possible ℝ 4 6 12 ∧ 12<partialMinimum 4 6 0 :=
  ⟨fun δ => projection_le_unprojected 4 6 δ (by decide),example4_7,by rw [six_set_comparison.2]; decide⟩

/-- The open eventual lower bound in Question 7.4. -/
def Question7_4 (K : Type*) [Field K] (d : ℕ) : Prop :=
  ∃J₀,∀J≥J₀,∀L,Possible K d J L → partialMinimum d J 0≤L

end
end TightJoints.SetTheory
