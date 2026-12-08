import VertexMinor.RectanglePlacement
import EvenDegeneracy.Random.FairParity

namespace VertexMinor.Bipartite
open Finset Matrix EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section

/-- All labelled ordered bipartite graphs on each prescribed k-set, including assignments
of vertices to either class independently of their side in the host. -/
def PivotUniversal {V : Type*} (G : Ordered V) (k : ℕ) : Prop :=
  ∀ S : Finset V, S.card=k → ∀H : Ordered S, G.MinorOn (Function.Embedding.subtype (·∈S)) H

theorem minor_relabel {A B V : Type*} (G : Ordered V) (H : Ordered B) (f : B ↪ V) (e : A ≃ B)
    (minor : G.MinorOn (e.toEmbedding.trans f) (H.restrict e.toEmbedding)) : G.MinorOn f H := by
  obtain ⟨G',piv,eq⟩ := minor
  refine ⟨G',piv,?_⟩
  apply Ordered.ext
  · ext i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    exact (congrArg (fun A : Ordered _ => A.graph.Adj i j) eq).to_iff
  · ext i
    obtain ⟨i,rfl⟩ := e.surjective i
    exact (congrArg (fun A : Ordered _ => i∈A.left) eq).to_iff

private def code (k : ℕ) (G : Ordered (Fin k)) : ((Fin k×Fin k)→Bool)×(Fin k→Bool) :=
  (fun ij=>decide (G.graph.Adj ij.1 ij.2),fun i=>decide (i∈G.left))

private theorem code_injective (k : ℕ) : Function.Injective (code k) := by
  intro G H eq
  apply Ordered.ext
  · ext i j
    have e := congrArg (fun z : ((Fin k×Fin k)→Bool)×(Fin k→Bool) =>z.1 (i,j)) eq
    simpa [code] using e
  · ext i
    have e := congrArg (fun z : ((Fin k×Fin k)→Bool)×(Fin k→Bool) =>z.2 i) eq
    simpa [code] using e

private noncomputable abbrev targets (k : ℕ) : Fintype (Ordered (Fin k)) :=
  Fintype.ofInjective _ (code_injective k)

theorem target_bound {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (k : ℕ)
    (P : Law ((I×J)→Bit)) {C : ℝ} (nn : 0≤C)
    (fixed : ∀ f : Fin k ↪ I⊕J, ∀H : Ordered (Fin k),
      prob P (fun A => ¬(ofMatrix (Function.curry A)).MinorOn f H)≤C) :
    prob P (fun A=>¬PivotUniversal (ofMatrix (Function.curry A)) k) ≤
      ((Fintype.card I+Fintype.card J:ℕ):ℝ)^k*(2:ℝ)^(k^2+k)*C := by
  letI := targets k
  let E (z : (Fin k ↪ I⊕J) × Ordered (Fin k)) (A : (I×J)→Bit) :=
    ¬(ofMatrix (Function.curry A)).MinorOn z.1 z.2
  have contain (A : (I×J)→Bit) (bad : ¬PivotUniversal (ofMatrix (Function.curry A)) k) : ∃z,E z A := by
    by_contra! all
    apply bad
    intro S size H
    let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using size)).symm
    let f := Function.Embedding.subtype (·∈S)
    apply minor_relabel _ H f e
    exact Classical.not_not.mp (all ⟨e.toEmbedding.trans f,H.restrict e.toEmbedding⟩)
  have count1 : Fintype.card (Fin k ↪ I⊕J) ≤ (Fintype.card I+Fintype.card J)^k := by
    convert Fintype.card_le_of_injective (fun f : Fin k ↪ I⊕J => f.toFun) (fun _ _ e=>Function.Embedding.ext (congrFun e)) using 1
    simp
  have count2 : Fintype.card (Ordered (Fin k)) ≤ 2^(k^2+k) := by
    convert Fintype.card_le_of_injective _ (code_injective k) using 1
    simp [pow_add,pow_two]
  calc _ ≤ prob P (fun A=>∃z,E z A) := prob_mono _ _ _ contain
       _ ≤ ∑z,prob P (E z) := prob_union_le _ _
       _ ≤ ∑_z : (Fin k ↪ I⊕J) × Ordered (Fin k), C := sum_le_sum (fun z _=>fixed ..)
       _ ≤ _ := by
         simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
         apply mul_le_mul_of_nonneg_right _ nn
         exact_mod_cast Nat.mul_le_mul count1 count2

end
end VertexMinor.Bipartite
