import TightJoints.SetTheory.Equality
import TightJoints.SetTheory.Questions

namespace TightJoints.SetTheory
open Finset CliquePowers
open scoped Classical
noncomputable section

/-- Equality characterization of Theorem 1.7 with its printed range. -/
def PrintedPartialEquality : Prop :=
  ∀ (r m k : ℕ), 0<r → 0<m → k≤r → ∀ (x : ℝ), ((r-k:ℕ):ℝ)≤x →
    (m:ℝ)=realChoose x (r-k) → ∀ A B : Finset (Finset ℕ), Certificate r m k A B →
    B.card=partialMinimum r m k →
    (B.card:ℝ)=(if k=r then 0 else realChoose x (r-k-1)) →
    ∃ X Y : Finset ℕ, Disjoint X Y ∧ (X.card:ℝ)=x ∧ Y.card=k ∧
      A=(X.powersetCard (r-k)).image (fun S => S∪Y) ∧
      B=(if k=r then ∅ else (X.powersetCard (r-k-1)).image (fun S => S∪Y))

theorem not_printedPartialEquality : ¬ PrintedPartialEquality := by
  intro claim
  obtain ⟨cert,minimum,count,absent⟩ := equality_endpoint_counterexample
  obtain ⟨X,_,_,size,_⟩ := claim 1 1 1 (by decide) (by decide) le_rfl (1/2) (by norm_num)
    (by simpa using count) _ _ cert (by simpa using minimum.symm) (by simp)
  exact absent ⟨X,size⟩

/-- Section 7.1's claimed facet interpretation using just the requirements
printed in Definition 7.2 for a family of lines. -/
def PrintedFacetInterpretation : Prop :=
  ∀ (d δ : ℕ), 0<d → ∀ (P : Finset ℕ) (H : Finset (Finset ℕ)),
    P.card=d+δ → (∀ E∈H,E.card=d+δ-1) →
    (∃ E : Fin d→Finset ℕ, Function.Injective E ∧ (∀ i,E i∈H) ∧
      Pairwise (fun i j => Disjoint (P\E i) (P\E j))) →
    d≤(H.filter (fun E => E⊆P)).card

theorem not_printedFacetInterpretation : ¬ PrintedFacetInterpretation := by
  intro claim
  let P : Finset ℕ := {0,1,2}
  let E : Finset ℕ := {0,1}
  let F : Finset ℕ := {2,3}
  have h := claim 2 1 (by decide) P {E,F} (by decide) (by decide)
    ⟨![E,F],by decide,by decide,by
      intro i j ij
      fin_cases i <;> fin_cases j <;> first | exact (ij rfl).elim | decide⟩
  have few : (({E,F} : Finset (Finset ℕ)).filter (fun S => S⊆P)).card=1 :=
    definition7_2_containment.2.2.2.2
  omega

/-- The literal maximum over projections in the first sentence of Question 7.3. -/
def PrintedMaximumFormula : Prop :=
  ∀ (K : Type) [Field K] (d J : ℕ), 0<d → 0<J →
    ∃ L, IsGreatest (Set.range (fun δ => partialMinimum (d+δ) J δ)) L ∧
      Possible K d J L ∧ ∀ b, Possible K d J b → L≤b

theorem not_printedMaximumFormula : ¬ PrintedMaximumFormula := by
  intro claim
  obtain ⟨L,greatest,_,least⟩ := claim ℝ 4 6 (by decide) (by decide)
  have lower : partialMinimum 4 6 0 ≤ L := greatest.2 ⟨0,rfl⟩
  obtain ⟨_,construction,strict⟩ := maximum_not_geometric_minimum
  have upper := least 12 construction
  omega

end
end TightJoints.SetTheory
