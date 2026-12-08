import BrownErdosSos.DiamondOverlap
import BrownErdosSos.DiamondMarks
import BrownErdosSos.IntervalAlternatives

namespace BrownErdosSos.EvenUpper
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {d t k z : ℕ} {H : Graph V}

/-- A walk of distinct diamond labels. Consecutive runs share the indicated
missing t-set at the ends of their main lists. -/
structure DiamondWalk (H : Graph V) (t z : ℕ) where
  run : ℕ→Run V
  mark : ℕ→Finset V
  legal : ∀i,i<z → Legal H t (run i)
  different : ∀i j,i<j → j<z → (run i).diamond≠(run j).diamond
  arity : ∀i,i≤z → (mark i).card=t
  missing : ∀i,i≤z → mark i∉shadow H t
  incoming : ∀i,i<z → mark i⊆vertices (run i).main
  outgoing : ∀i,i<z → mark (i+1)⊆vertices (run i).main

def batch (F : ℕ→Graph V) (a b : ℕ) := (Ico a b).biUnion F
def DiamondWalk.piece (W : DiamondWalk H t z) (i : ℕ) := (W.run i).all
def DiamondWalk.half (W : DiamondWalk H t z) (i : ℕ) := (W.run i).main.card-1
def DiamondWalk.total (W : DiamondWalk H t z) := batch W.piece 0 z

theorem DiamondWalk.half_pos (W : DiamondWalk H t z) (i) (hi : i<z) : 0<W.half i := by
  have cap := (W.legal i hi).sizes.1; unfold half; omega
theorem DiamondWalk.piece_card (W : DiamondWalk H t z) (i) (hi : i<z) :
    (W.piece i).card=2*W.half i := by
  have c := (W.legal i hi).total_size; have cap := (W.legal i hi).sizes.1
  dsimp [piece,half]; omega
theorem DiamondWalk.main_card (W : DiamondWalk H t z) (i) (hi : i<z) :
    (W.run i).main.card=W.half i+1 := by
  have cap := (W.legal i hi).sizes.1; dsimp [half]; omega

theorem batch_mem {F : ℕ→Graph V} {a b i : ℕ} (lo : a≤i) (hi : i<b) : F i⊆batch F a b :=
  subset_biUnion_of_mem _ (mem_Ico.mpr ⟨lo,hi⟩)
theorem batch_sub {F G : ℕ→Graph V} {a b l r : ℕ} (left : l≤a) (right : b≤r)
    (sub : ∀i,a≤i → i<b → F i⊆G i) : batch F a b⊆batch G l r := by
  apply biUnion_subset.mpr
  intro i hi; obtain ⟨ai,ib⟩ := mem_Ico.mp hi
  exact (sub i ai ib).trans (batch_mem (left.trans ai) (ib.trans_le right))

@[simp] theorem batch_unit (F : ℕ→Graph V) (a : ℕ) : batch F a (a+1)=F a := by
  simp [batch,Nat.Ico_succ_singleton]

theorem batch_succ (F : ℕ→Graph V) {a b} (ab : a≤b) : batch F a (b+1)=batch F a b∪F b := by
  rw [batch,Nat.Ico_succ_right_eq_insert_Ico ab,biUnion_insert,union_comm]; rfl

theorem batch_card {F : ℕ→Graph V} {a b : ℕ}
    (dis : ∀i j,a≤i → i<j → j<b → Disjoint (F i) (F j)) :
    (batch F a b).card=segment (fun i=>(F i).card) a b := by
  apply card_biUnion
  intro i hi j hj ne
  obtain ⟨ai,ib⟩ := mem_Ico.mp hi
  obtain ⟨aj,jb⟩ := mem_Ico.mp hj
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact dis i j ai lt jb
  · exact (dis j i aj gt ib).symm

theorem segment_congr {f g : ℕ→ℕ} {a b} (eq : ∀i,a≤i → i<b → f i=g i) :
    segment f a b=segment g a b := sum_congr rfl (fun i hi=>eq i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)

theorem batch_span {F : ℕ→Graph V} {p : ℕ→Finset V} {a b : ℕ} (ab : a<b)
    (size : ∀i,a≤i → i<b → (vertices (F i)).card≤d*(F i).card+t)
    (arity : ∀i,a<i → i<b → (p i).card=t)
    (left : ∀i,a≤i → i<b → p i⊆vertices (F i))
    (right : ∀i,a≤i → i<b → p (i+1)⊆vertices (F i)) :
    (vertices (batch F a b)).card≤d*segment (fun i=>(F i).card) a b+t := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases eq : a=b
    · subst b; simpa using size a le_rfl (by omega)
    have lt : a<b := by omega
    have prev := ih lt (fun i ai ib=>size i ai (by omega)) (fun i ai ib=>arity i ai (by omega))
      (fun i ai ib=>left i ai (by omega)) (fun i ai ib=>right i ai (by omega))
    have endSpan := size b lt.le (by omega)
    have shared : p b⊆vertices (batch F a b) := by
      have h := (right (b-1) (by omega) (by omega)).trans (vertices_mono
        (batch_mem (F:=F) (a:=a) (b:=b) (by omega) (show b-1<b by omega)))
      simpa [show b-1+1=b by omega] using h
    have overlap := card_le_card (subset_inter shared (left b lt.le (by omega)))
    rw [arity b lt (by omega)] at overlap
    have balance := card_union_add_card_inter (vertices (batch F a b)) (vertices (F b))
    rw [batch_succ _ lt.le,vertices_union,segment_succ _ lt.le,Nat.mul_add]
    omega

theorem choose_sum {I : Type*} (s : Finset I) (lo hi : I→ℕ) (bounds : ∀x∈s,lo x≤hi x)
    {g : ℕ} (l : ∑x∈s,lo x≤g) (r : g≤∑x∈s,hi x) :
    ∃f : I→ℕ,(∀x∈s,lo x≤f x ∧ f x≤hi x) ∧ ∑x∈s,f x=g := by
  induction s using Finset.induction_on generalizing g with
  | empty => exact ⟨lo,by simp,by simpa using le_antisymm l r⟩
  | @insert x s fresh ih =>
    rw [sum_insert fresh] at l r
    let v := max (lo x) (g-∑i∈s,hi i)
    have hx := bounds x (mem_insert_self ..)
    have rem := sum_le_sum (fun i hi'=>bounds i (mem_insert_of_mem hi') : ∀i∈s,lo i≤hi i)
    have low : (∑i∈s,lo i)≤g-v := by dsimp [v]; omega
    have high : g-v≤∑i∈s,hi i := by dsimp [v]; omega
    obtain ⟨f,hf,sum⟩ := ih (fun i hi'=>bounds i (mem_insert_of_mem hi')) low high
    let f' := Function.update f x v
    have same i (is : i∈s) : f' i=f i := Function.update_of_ne (ne_of_mem_of_not_mem is fresh) ..
    refine ⟨f',?_,?_⟩
    · intro i hi'
      rcases mem_insert.mp hi' with rfl|is
      · dsimp [f',v]; simp only [Function.update_self]; omega
      · rw [same i is]; exact hf i is
    · rw [sum_insert fresh,sum_congr rfl same,sum]
      simp only [f',Function.update_self]; dsimp [v]; omega

end
end BrownErdosSos.EvenUpper
