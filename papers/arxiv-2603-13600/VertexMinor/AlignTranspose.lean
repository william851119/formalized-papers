import VertexMinor.AlignOneSide

namespace VertexMinor.Bipartite.Align
open Matrix EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {V W I J U T L R : Type*}

def reverse (G : Ordered V) : Ordered V where
  graph := G.graph
  left := G.leftᶜ
  cross h := by have := G.cross h; change (_ ↔ ¬ _); tauto

private theorem reverse_pivot (G : Ordered V) (u v : V) (e : G.graph.Adj u v) :
    reverse (G.pivot u v e)=(reverse G).pivot u v e := by
  apply Ordered.ext
  · rfl
  ext x
  by_cases h : x=u ∨ x=v <;> simp [reverse,Ordered.pivot,Ordered.exchanged,h]

private theorem reverse_pivots {G H : Ordered V} (h : G.Pivots H) :
    (reverse G).Pivots (reverse H) := by
  induction h with
  | refl => exact .refl
  | step _ u v e ih => rw [reverse_pivot]; exact ih.step u v e

private theorem reverse_minor {G : Ordered V} {H : Ordered W} {f : W ↪ V} (h : G.MinorOn f H) :
    (reverse G).MinorOn f (reverse H) := by
  obtain ⟨K,path,rfl⟩ := h
  exact ⟨_,reverse_pivots path,rfl⟩

private theorem reverse_restrict (A : Mat I J) :
    (reverse (ofMatrix A)).restrict (Equiv.sumComm J I).toEmbedding=ofMatrix A.transpose := by
  apply Ordered.ext
  · ext (i|j) (u|v) <;> rfl
  · ext (i|j) <;> simp [reverse,Ordered.restrict,ofMatrix]

private theorem transpose_reverse (A : Mat I J) :
    (ofMatrix A.transpose).restrict (Equiv.sumComm I J).toEmbedding=reverse (ofMatrix A) := by
  apply Ordered.ext
  · ext (i|j) (u|v) <;> rfl
  · ext (i|j) <;> simp [reverse,Ordered.restrict,ofMatrix]

theorem transpose_minor {A : Mat I J} {B : Mat U T} {f : U⊕T ↪ I⊕J}
    (h : (ofMatrix A).MinorOn f (ofMatrix B)) :
    (ofMatrix A.transpose).MinorOn
      ((Equiv.sumComm T U).toEmbedding.trans (f.trans (Equiv.sumComm I J).toEmbedding))
      (ofMatrix B.transpose) := by
  have s : (ofMatrix A.transpose).MinorOn _ (reverse (ofMatrix A)) := ⟨_,.refl,transpose_reverse A⟩
  have t : (reverse (ofMatrix B)).MinorOn _ (ofMatrix B.transpose) := ⟨_,.refl,reverse_restrict B⟩
  exact (s.trans (reverse_minor h)).trans t

def transposeEquiv (I J : Type*) : Mat I J ≃ Mat J I :=
  ⟨Matrix.transpose,Matrix.transpose,fun _=>rfl,fun _=>rfl⟩

def shuffle (a b : ℕ) (L : Type*) : Idx a (Idx b L) ≃ Idx b (Idx a L) where
  toFun
    | .inl i => .inr (.inl i)
    | .inr (.inl j) => .inl j
    | .inr (.inr l) => .inr (.inr l)
  invFun
    | .inl j => .inr (.inl j)
    | .inr (.inl i) => .inl i
    | .inr (.inr l) => .inr (.inr l)
  left_inv := by rintro (i|(j|l)) <;> rfl
  right_inv := by rintro (j|(i|l)) <;> rfl

def secondInput (m a b : ℕ) (L R : Type*) :
    Mat (Idx a (Idx b L)) (Idx m R) ≃ Mat (Idx m R) (Idx b (Idx a L)) :=
  (transposeEquiv _ _).trans (Matrix.reindex (Equiv.refl _) (shuffle a b L))

def twoInclusion (m a b : ℕ) (L R : Type*) :
    Idx a L ⊕ Idx b R ↪ Idx m (Idx b L) ⊕ Idx a (Idx m R) where
  toFun
    | .inl (.inl i) => .inr (.inl i)
    | .inl (.inr l) => .inl (.inr (.inr l))
    | .inr (.inl j) => .inl (.inr (.inl j))
    | .inr (.inr r) => .inr (.inr (.inr r))
  inj' := by rintro ((i|l)|(j|r)) ((i'|l')|(j'|r')) h <;> simp_all

def twoRun (m a b : ℕ) {L R : Type*}
    (A : Mat (Idx m (Idx b L)) (Idx a (Idx m R))) : Option (Mat (Idx a L) (Idx b R)) := do
  let B ← run m a A
  let D ← run m b (secondInput m a b L R B)
  return D.transpose

theorem two_minor (m a b : ℕ) {A : Mat (Idx m (Idx b L)) (Idx a (Idx m R))}
    {D : Mat (Idx a L) (Idx b R)} (ok : twoRun m a b A=some D) :
    (ofMatrix A).MinorOn (twoInclusion m a b L R) (ofMatrix D) := by
  cases h₁ : run m a A with
  | none => simp [twoRun,h₁] at ok
  | some B =>
    cases h₂ : run m b (secondInput m a b L R B) with
    | none => simp [twoRun,h₁,h₂] at ok
    | some E =>
      simp [twoRun,h₁,h₂] at ok
      subst D
      have step₁ := run_some_minor m a A h₁
      have perm := reindex_minor B.transpose (Equiv.refl _) (shuffle a b L)
      have step₂ := transpose_minor (perm.trans (run_some_minor m b _ h₂))
      have path := step₁.trans step₂
      convert path using 1
      ext ((i|l)|(j|r)) <;> rfl

end
end VertexMinor.Bipartite.Align
