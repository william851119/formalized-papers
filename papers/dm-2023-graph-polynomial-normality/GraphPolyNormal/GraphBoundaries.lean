import GraphPolyNormal.GraphApplications
import GraphPolyNormal.CriterionBoundaries

namespace GraphPolyNormal.Graphs
open SimpleGraph Matrix Polynomial Filter Asymptotics
open scoped Classical
noncomputable section

private theorem bot_lap {V : Type*} [Fintype V] [DecidableEq V] :
    (⊥:SimpleGraph V).lapMatrix ℝ=0 := by
  ext i j
  simp [lapMatrix,degMatrix,SimpleGraph.adjMatrix,Matrix.diagonal]

private theorem bot_signless {V : Type*} [Fintype V] [DecidableEq V] :
    signless (⊥:SimpleGraph V) ℝ=0 := by
  ext i j
  simp [signless,degMatrix,SimpleGraph.adjMatrix,Matrix.diagonal]

theorem edgeless_rows (n : ℕ) :
    let G : SimpleGraph (Fin n) := ⊥
    unsignedRow (G.lapMatrix ℝ).charpoly=X^n ∧
    unsignedRow (signless G ℝ).charpoly=X^n ∧ unsignedRow (Chromatic.polynomial G)=X^n := by
  dsimp only
  have eq : unsignedRow (X^n)=X^n := by
    ext k
    by_cases e : k=n
    · subst k; simp [unsignedRow_coeff,pow_add,←mul_pow,coeff_X_pow]
    · simp [unsignedRow_coeff,coeff_X_pow,e]
  have chrom : Chromatic.polynomial (⊥:SimpleGraph (Fin n))=X^n := by
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℝ))).mono
    rintro _ ⟨q,rfl⟩
    change (Chromatic.polynomial (⊥:SimpleGraph (Fin n))).eval (q:ℝ)=(X^n:ℝ[X]).eval (q:ℝ)
    rw [Chromatic.coloring_evaluation]
    let equiv : (⊥ : SimpleGraph (Fin n)).Coloring (Fin q) ≃ (Fin n→Fin q) :=
      ⟨fun a=>a,fun f=>Coloring.mk f (by simp),fun _=>rfl,fun _=>rfl⟩
    simp [Fintype.card_congr equiv]
  simp [bot_lap,bot_signless,chrom,Matrix.charpoly_zero,eq]

theorem edgeless_boundary :
    let G (n : ℕ) : SimpleGraph (Fin n) := ⊥
    ((fun n=>((G n).edgeFinset.card:ℝ)) =o[atTop] fun n=>(rankSize (G n):ℝ)^2) ∧
    ((fun n=>((G n).edgeFinset.card:ℝ)) =o[atTop] fun n=>(signlessRank (G n):ℝ)^2) ∧
    ¬Normal (fun n=>unsignedRow ((G n).lapMatrix ℝ).charpoly) ∧
    ¬Normal (fun n=>unsignedRow (signless (G n) ℝ).charpoly) ∧
    ¬Normal (fun n=>unsignedRow (Chromatic.polynomial (G n))) := by
  dsimp only
  have h (n : ℕ) : ((⊥:SimpleGraph (Fin n)).edgeFinset.card:ℝ)=0 := by
    rw [SimpleGraph.edgeFinset_bot]; simp
  simp only [h,(edgeless_rows _).1,(edgeless_rows _).2.1,(edgeless_rows _).2.2]
  exact ⟨isLittleO_zero ..,isLittleO_zero ..,monomial_boundary.2.2.2,monomial_boundary.2.2.2,monomial_boundary.2.2.2⟩

end
end GraphPolyNormal.Graphs
