import VertexMinor.BipartiteUnion
import VertexMinor.BipartiteSizes

namespace VertexMinor.Bipartite
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Finset Matrix EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- A reachable target on the retained rectangle lifts to the same labelled target in the host. -/
theorem fixed_of_local {u v l r m d t : ℕ} (f : Fin v⊕Fin l ↪ I) (g : Fin u⊕Fin r ↪ J)
    (roomL : m+v+l+d+2*t≤Fintype.card I) (roomR : u+m+r+d+2*t≤Fintype.card J)
    (Y : Matrix (Fin u⊕Fin l) (Fin v⊕Fin r) Bit) {p : ℝ} (hp : 0≤p) (hq : p≤1) (ε δ : ℝ)
    (fair : prob (iidBits (1/2) (by norm_num) (by norm_num) (PreL v l m d×PreR u r m d))
      (fun M=>¬(ofMatrix (Function.curry M)).MinorOn (labels (keepL v l m d) (keepR u r m d)) (ofMatrix Y))≤ε)
    (mix : ∀Bad : Matrix (PreL v l m d) (PreR u r m d) Bit→Prop,
      prob (iidBits p hp hq ((PreL v l m d⊕Fin (2*t))×(PreR u r m d⊕Fin (2*t)))) (fun A=>
        ∀D, (ofMatrix (Function.curry A)).MinorOn
          (joinSides (Function.Embedding.inl : PreL v l m d ↪ PreL v l m d ⊕ Fin (2*t))
            (Function.Embedding.inl : PreR u r m d ↪ PreR u r m d ⊕ Fin (2*t))) (ofMatrix D) → Bad D)
        ≤ prob (iidBits (1/2) (by norm_num) (by norm_num) (PreL v l m d×PreR u r m d))
          (fun D=>Bad (Function.curry D))+δ) :
    prob (iidBits p hp hq (I×J)) (fun A=>¬(ofMatrix (Function.curry A)).MinorOn (labels f g) (ofMatrix Y))≤ε+δ := by
  obtain ⟨i,j,hi,hj⟩ := place f g roomL roomR
  let U := PreL v l m d
  let V := PreR u r m d
  let si : U ↪ U⊕Fin (2*t) := Function.Embedding.inl
  let sj : V ↪ V⊕Fin (2*t) := Function.Embedding.inl
  let B (D : Matrix U V Bit) := ¬(ofMatrix D).MinorOn (labels (keepL v l m d) (keepR u r m d)) (ofMatrix Y)
  let E (A : Matrix (U⊕Fin (2*t)) (V⊕Fin (2*t)) Bit) :=
    ∀D, (ofMatrix A).MinorOn (joinSides si sj) (ofMatrix D) → B D
  have agreeing : (labels (keepL v l m d) (keepR u r m d)).trans ((joinSides si sj).trans (joinSides i j))=labels f g := by
    ext z
    rcases z with (x|x)|(y|y)
    · exact congrArg Sum.inr (hj (.inl x))
    · exact congrArg Sum.inl (hi (.inr x))
    · exact congrArg Sum.inl (hi (.inl y))
    · exact congrArg Sum.inr (hj (.inr y))
  have bad (A : I×J→Bit) (h : ¬(ofMatrix (Function.curry A)).MinorOn (labels f g) (ofMatrix Y)) :
      E (Matrix.submatrix (Function.curry A) i j) := by
    intro D hit minor
    have first : (ofMatrix (Function.curry A)).MinorOn (joinSides i j)
        (ofMatrix (Matrix.submatrix (Function.curry A) i j)) := ⟨_,.refl,restrict_matrix ..⟩
    apply h
    rw [←agreeing]
    exact (first.trans hit).trans minor
  have sub := prob_mono (iidBits p hp hq (I×J))
    (fun A=>¬(ofMatrix (Function.curry A)).MinorOn (labels f g) (ofMatrix Y))
    (fun A=>E (Matrix.submatrix (Function.curry A) i j)) bad
  rw [submatrix_prob i j p hp hq E] at sub
  apply sub.trans
  convert (mix B).trans (add_le_add fair (le_refl δ)) using 1
  congr!

end
end VertexMinor.Bipartite
