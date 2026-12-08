import VertexMinor.AlignUniform
import VertexMinor.OrderedPivot

namespace VertexMinor.Bipartite.Align
open Matrix EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {I J L R : Type*}

abbrev Idx (m : ℕ) (L : Type*) := Fin m ⊕ L
abbrev Mat (L R : Type*) := Matrix L R Bit

/-- Split off the next helper or target from the head of its ordered list. -/
def pop (m : ℕ) (L : Type*) : Idx (m+1) L ≃ Option (Idx m L) where
  toFun
    | .inl i => Fin.cases none (fun j=>some (.inl j)) i
    | .inr x => some (.inr x)
  invFun
    | none => .inl 0
    | some (.inl i) => .inl i.succ
    | some (.inr x) => .inr x
  left_inv := by rintro (i|x); exact Fin.cases rfl (fun _=>rfl) i; rfl
  right_inv := by rintro (_|(i|x)) <;> rfl

/-- After success the transferred target joins the vertices to be retained. -/
def joined (m : ℕ) (L : Type*) : Idx m (Option L) ≃ Option (Idx m L) where
  toFun
    | .inl i => some (.inl i)
    | .inr none => none
    | .inr (some v) => some (.inr v)
  invFun
    | none => .inr none
    | some (.inl i) => .inl i
    | some (.inr v) => .inr (some v)
  left_inv := by rintro (i|(_|v)) <;> rfl
  right_inv := by rintro (_|(i|v)) <;> rfl

def rebase (n : ℕ) (L : Type*) := (pop n L).trans (joined n L).symm
def emptyIdx (L : Type*) : Idx 0 L ≃ L := Equiv.emptySum _ _

/-- Retaining the target after a pivot swaps its row with that of the
discarded helper and applies the binary Schur update to other entries. -/
def move (A : Mat (Option I) (Option J)) : Mat (Option I) J
  | none,j => A none (some j)
  | some i,j => A (some i) (some j)+A (some i) none*A none (some j)

def stay (A : Mat (Option I) (Option J)) : Mat I (Option J) := fun i j=>A (some i) j

/-- Given the pivot bit and discarded column, the transformed rectangle determines
the entire initial matrix. Thus success leaves an independent fair output. -/
def moveData : Mat (Option I) (Option J) ≃ Bit × (I→Bit) × Mat (Option I) J where
  toFun A := (A none none,fun i=>A (some i) none,move A)
  invFun
    | (b,_,_),none,none => b
    | (_,d,_),some i,none => d i
    | (_,_,M),none,some j => M none j
    | (_,d,M),some i,some j => M (some i) j+d i*M none j
  left_inv := by
    intro A; ext (i|i) (j|j) <;> first | rfl | exact CharTwo.add_cancel_right ..
  right_inv := by
    rintro ⟨b,d,M⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rfl
    · rfl
    ext (i|i) j <;> first | rfl | exact CharTwo.add_cancel_right ..

def stayData : Mat (Option I) (Option J) ≃ Bit × (J→Bit) × Mat I (Option J) where
  toFun A := (A none none,fun j=>A none (some j),stay A)
  invFun
    | (b,_,_),none,none => b
    | (_,r,_),none,some j => r j
    | (_,_,M),some i,j => M i j
  left_inv := by intro A; ext (i|i) (j|j) <;> rfl
  right_inv := fun _=>rfl

/-- Success and failure coordinates for a full alignment trial, with the actual labels. -/
def successData (m t : ℕ) (L R : Type*) :
    Mat (Idx (m+1) L) (Idx (t+1) R) ≃ Bit × (Idx m L → Bit) × Mat (Idx m (Option L)) (Idx t R) :=
  ((Matrix.reindex (pop m L) (pop t R)).trans moveData).trans
    ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (Matrix.reindex (joined m L).symm (Equiv.refl _))))

def failureData (m t : ℕ) (L R : Type*) :
    Mat (Idx (m+1) L) (Idx (t+1) R) ≃ Bit × (Idx t R → Bit) × Mat (Idx m L) (Idx (t+1) R) :=
  ((Matrix.reindex (pop m L) (pop t R)).trans stayData).trans
    ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (Matrix.reindex (Equiv.refl _) (pop t R).symm)))

end
end VertexMinor.Bipartite.Align
