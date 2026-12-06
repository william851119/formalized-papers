import GLS.Induction
import GLS.Blocks
import GLS.LemmaTwo

namespace GLS
open Finset SimpleGraph
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Theorem 1 with the paper's division of the vertex count into full clique blocks and a remainder. -/
theorem theorem_one (G : SimpleGraph V) [DecidableRel G.Adj] (t Δ a b : ℕ) (ht : 3≤t)
    (maxDeg : G.maxDegree≤Δ) (card : Fintype.card V=a*(Δ+1)+b) (hb : b≤Δ) :
    (G.cliqueFinset t).card ≤ a*(Δ+1).choose t + b.choose t := by
  have bound := bound_from_average t Δ (by omega) (fun W _ _ H _ ↦ lemma_two H ht) G
    (fun v ↦ (G.degree_le_maxDegree v).trans maxDeg)
  rw [card,extremalCount_parts (Δ+1) t a b (by omega) (by omega)] at bound
  exact bound

/-- The printed form allows integer a and b. The cardinality decomposition
and 0≤b≤Δ already imply that a is nonnegative. -/
theorem theorem_one_integer (G : SimpleGraph V) [DecidableRel G.Adj] (t Δ : ℕ) (a b : ℤ)
    (ht : 3≤t) (maxDeg : G.maxDegree≤Δ) (size : (Fintype.card V:ℤ)=a*(Δ+1)+b)
    (hb : 0≤b) (hΔ : b≤Δ) :
    ((G.cliqueFinset t).card:ℤ) ≤ a*((Δ+1).choose t:ℕ)+(b.toNat.choose t:ℕ) := by
  have ha : 0≤a := by
    by_contra! neg
    have h := Int.mul_le_mul_of_nonneg_right (show a≤(-1:ℤ) by omega) (show (0:ℤ)≤Δ+1 by omega)
    simp only [neg_one_mul] at h
    omega
  lift a to ℕ using ha
  lift b to ℕ using hb
  have natSize : Fintype.card V=a*(Δ+1)+b := by exact_mod_cast size
  have h := theorem_one G t Δ a b ht maxDeg natSize (by exact_mod_cast hΔ)
  simpa only [Int.toNat_natCast,Nat.cast_add,Nat.cast_mul] using (Int.ofNat_le.mpr h)

/-- The displayed upper bound is attained by the indicated disjoint union of complete graphs. -/
theorem theorem_one_sharp (t Δ a b : ℕ) (ht : 3≤t) (hb : b≤Δ) :
    let s := blockSizes a Δ b
    let G := blockGraph s
    Fintype.card ((i : Option (Fin a)) × Fin (s i))=a*(Δ+1)+b ∧
      G.maxDegree≤Δ ∧ (G.cliqueFinset t).card = a*(Δ+1).choose t+b.choose t := by
  obtain ⟨size,bound,cliques⟩ := extremal_example t a Δ b (by omega) hb
  exact ⟨size,(blockGraph _).maxDegree_le_of_forall_degree_le Δ bound,cliques⟩

end
end GLS
