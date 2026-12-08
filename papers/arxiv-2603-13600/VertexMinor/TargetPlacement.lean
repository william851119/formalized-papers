import VertexMinor.BipartiteRestriction
import VertexMinor.AlignStep

namespace VertexMinor.Bipartite
set_option backward.isDefEq.respectTransparency false
open Finset Matrix EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {X I J : Type*}

/-- The labels in each desired class may come from either initial side. -/
def labels {u v l r : ℕ} (left : Fin v⊕Fin l ↪ I) (right : Fin u⊕Fin r ↪ J) :
    (Fin u⊕Fin l)⊕(Fin v⊕Fin r) ↪ I⊕J :=
  (Equiv.sumSumSumComm (Fin u) (Fin l) (Fin v) (Fin r)).toEmbedding.trans
    ((Equiv.sumCongr (Equiv.sumComm (Fin u) (Fin v)) (Equiv.refl _)).toEmbedding.trans
    ((Equiv.sumSumSumComm (Fin v) (Fin u) (Fin l) (Fin r)).toEmbedding.trans (joinSides left right)))

@[simp] theorem labels_LL {u v l r : ℕ} (f : Fin v⊕Fin l ↪ I) (g : Fin u⊕Fin r ↪ J) (x : Fin l) :
    labels f g (.inl (.inr x))=.inl (f (.inr x)) := rfl

@[simp] theorem labels_RL {u v l r : ℕ} (f : Fin v⊕Fin l ↪ I) (g : Fin u⊕Fin r ↪ J) (x : Fin u) :
    labels f g (.inl (.inl x))=.inr (g (.inl x)) := rfl

@[simp] theorem labels_LR {u v l r : ℕ} (f : Fin v⊕Fin l ↪ I) (g : Fin u⊕Fin r ↪ J) (x : Fin v) :
    labels f g (.inr (.inl x))=.inl (f (.inl x)) := rfl

@[simp] theorem labels_RR {u v l r : ℕ} (f : Fin v⊕Fin l ↪ I) (g : Fin u⊕Fin r ↪ J) (x : Fin r) :
    labels f g (.inr (.inr x))=.inr (g (.inr x)) := rfl

private def enumeration (A : Type*) [Fintype A] (P : A→Prop) :
    (Fin (Fintype.card {x // P x}) ⊕ Fin (Fintype.card {x // ¬P x})) ≃ A :=
  (Equiv.sumCongr (Fintype.equivFin _).symm (Fintype.equivFin _).symm).trans (Equiv.sumCompl P)

private theorem enum_yes {A : Type*} [Fintype A] (P : A→Prop) (x) : P (enumeration A P (.inl x)) :=
  ((Fintype.equivFin {a // P a}).symm x).property

private theorem enum_no {A : Type*} [Fintype A] (P : A→Prop) (x) : ¬P (enumeration A P (.inr x)) :=
  ((Fintype.equivFin {a // ¬P a}).symm x).property

private def factorSide {B A C : Type*} (f : B→A⊕C) (into : ∀x,∃a,f x=.inl a)
    (inj : Function.Injective f) : B ↪ A :=
  ⟨fun x=>(into x).choose,fun x y eq=>inj ((into x).choose_spec.trans ((congrArg Sum.inl eq).trans (into y).choose_spec.symm))⟩

private theorem apart {D : Set X} (x : D) (y : {z // z∉D}) : x.val≠y.val :=
  fun eq=>y.prop (eq ▸ x.prop)

/-- Enumerate every possible root placement, while retaining the desired labelled ordered graph. -/
theorem represent [Fintype X] (f : X ↪ I⊕J) (H : Ordered X) :
    ∃ (u v l r : ℕ) (i : Fin v⊕Fin l ↪ I) (j : Fin u⊕Fin r ↪ J)
      (e : (Fin u⊕Fin l)⊕(Fin v⊕Fin r) ≃ X) (Y : Matrix (Fin u⊕Fin l) (Fin v⊕Fin r) Bit),
      u+v+l+r=Fintype.card X ∧ e.toEmbedding.trans f=labels i j ∧ H.restrict e.toEmbedding=ofMatrix Y := by
  let L := {x:X // x∈H.left}
  let R := {x:X // x∉H.left}
  let P (x:L) := ∃j:J,f x.val=.inr j
  let Q (x:R) := ∃i:I,f x.val=.inl i
  let a := enumeration L P
  let b := enumeration R Q
  let e := (Equiv.sumCongr a b).trans (Equiv.sumCompl (·∈H.left))
  let i' := Sum.elim (fun x=>(b (.inl x)).val) (fun y=>(a (.inr y)).val)
  let j' := Sum.elim (fun x=>(a (.inl x)).val) (fun y=>(b (.inr y)).val)
  have li : ∀x,∃i,f (i' x)=.inl i := by
    rintro (x|y)
    · exact enum_yes Q x
    · change ∃i,f (a (.inr y)).val=.inl i
      have h := enum_no P y
      cases eq : f (a (.inr y)).val with
      | inl i => exact ⟨i,rfl⟩
      | inr j => exact False.elim (h ⟨j,eq⟩)
  have rj : ∀x,∃j,Sum.swap (f (j' x))=.inl j := by
    rintro (x|y)
    · obtain ⟨j,hj⟩ := enum_yes P x
      exact ⟨j,congrArg Sum.swap hj⟩
    · change ∃j,Sum.swap (f (b (.inr y)).val)=.inl j
      have h := enum_no Q y
      cases eq : f (b (.inr y)).val with
      | inr j => exact ⟨j,rfl⟩
      | inl i => exact False.elim (h ⟨i,eq⟩)
  have la : Function.Injective i' := by
    rintro (x|x) (y|y) eq
    · exact congrArg Sum.inl (Sum.inl.inj (b.injective (Subtype.ext eq)))
    · exact False.elim (apart (a (.inr y)) (b (.inl x)) eq.symm)
    · exact False.elim (apart (a (.inr x)) (b (.inl y)) eq)
    · exact congrArg Sum.inr (Sum.inr.inj (a.injective (Subtype.ext eq)))
  have rb : Function.Injective j' := by
    rintro (x|x) (y|y) eq
    · exact congrArg Sum.inl (Sum.inl.inj (a.injective (Subtype.ext eq)))
    · exact False.elim (apart (a (.inl x)) (b (.inr y)) eq)
    · exact False.elim (apart (a (.inl y)) (b (.inr x)) eq.symm)
    · exact congrArg Sum.inr (Sum.inr.inj (b.injective (Subtype.ext eq)))
  let i := factorSide (fun x=>f (i' x)) li (f.injective.comp la)
  let j := factorSide (fun x=>Sum.swap (f (j' x))) rj ((Equiv.sumComm I J).injective.comp (f.injective.comp rb))
  have lm (x) : f (i' x)=.inl (i x) := (li x).choose_spec
  have rm (x) : f (j' x)=.inr (j x) := by
    have eq : Sum.swap (f (j' x))=.inl (j x) := (rj x).choose_spec
    exact (Equiv.sumComm I J).injective eq
  let Y x y := Kernel.of_adj H.graph (e (.inl x)) (e (.inr y))
  refine ⟨_,_,_,_,i,j,e,Y,?_,?_,?_⟩
  · have cnt := Fintype.card_congr e
    simp only [Fintype.card_sum,Fintype.card_fin] at cnt
    omega
  · ext z
    rcases z with (x|x)|(y|y)
    · exact rm (.inl x)
    · exact lm (.inr x)
    · exact lm (.inl y)
    · exact rm (.inr y)
  · have left (x) : e (.inl x)∈H.left := (a x).prop
    have right (y) : e (.inr y)∉H.left := (b y).prop
    apply Ordered.ext
    · ext x y
      rcases x with x|x <;> rcases y with y|y
      · exact iff_false_intro (fun h=>((H.cross h).mp (left x)) (left y))
      · change H.graph.Adj _ _ ↔ (if H.graph.Adj _ _ then (1:Bit) else 0)=1
        simp
      · change H.graph.Adj _ _ ↔ (if H.graph.Adj _ _ then (1:Bit) else 0)=1
        rw [H.graph.adj_comm (e.toEmbedding (.inr x)) (e.toEmbedding (.inl y))]
        simp
      · exact iff_false_intro (fun h=>(right x) ((H.cross h).mpr (right y)))
    · ext x
      rcases x with x|x
      · exact iff_of_true (left x) ⟨_,rfl⟩
      · exact iff_of_false (right x) (by simp [ofMatrix])

end
end VertexMinor.Bipartite
