import BrownErdosSos.DiamondGrowth

namespace BrownErdosSos.EvenUpper
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {A B C : Graph V} {t d : ℕ}

inductive Chain (t : ℕ) (A : Graph V) : Graph V → Prop where
  | refl : Chain t A A
  | add {B : Graph V} {e : Finset V} (old : Chain t A B) (fresh : e∉B)
      (attach : t≤(e∩vertices B).card) : Chain t A (insert e B)

theorem Chain.sub (h : Chain t A B) : A⊆B := by
  induction h with
  | refl => exact Subset.rfl
  | add _ _ _ ih => exact ih.trans (subset_insert ..)

theorem Chain.trans (ab : Chain t A B) (bc : Chain t B C) : Chain t A C := by
  induction bc with
  | refl => exact ab
  | add _ fresh touch ih => exact ih.add fresh touch

theorem Chain.join (h : Chain t A B) (C : Graph V) : Chain t (A∪C) (B∪C) := by
  induction h with
  | refl => exact .refl
  | @add B e old fresh touch ih =>
    rw [insert_union]
    by_cases mem : e∈B∪C
    · simpa [insert_eq_of_mem mem] using ih
    · exact ih.add mem (touch.trans (card_le_card (inter_subset_inter_left
        (vertices_mono (subset_union_left : B⊆B∪C)))))

theorem Chain.combine {A' B' : Graph V} (h : Chain t A B) (h' : Chain t A' B') :
    Chain t (A∪A') (B∪B') :=
  (h.join A').trans (by simpa [union_comm] using h'.join B)

theorem Chain.attach_many {A B : Graph V} (sub : A⊆B)
    (attach : ∀e∈B,e∉A → t≤(e∩vertices A).card) : Chain t A B := by
  by_cases eq : A=B
  · subst B; exact .refl
  obtain ⟨e,eb,ea⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
  have one := (Chain.refl (t:=t) (A:=A)).add ea (attach e eb ea)
  apply one.trans (Chain.attach_many (A:=insert e A) (insert_subset eb sub) ?_)
  intro p pb pa
  exact (attach p pb (fun h=>pa (mem_insert_of_mem h))).trans (card_le_card
    (inter_subset_inter_left (vertices_mono (subset_insert e A))))
termination_by B.card-A.card
decreasing_by
  have size := card_le_card (insert_subset eb sub)
  rw [card_insert_of_notMem ea] at size ⊢
  omega

theorem Chain.span (h : Chain t A B) (un : Uniform B (d+t)) (start : (vertices A).card≤d*A.card+t) :
    (vertices B).card≤d*B.card+t := by
  induction h with
  | refl => exact start
  | @add F e old fresh touch ih =>
    have upper := ih (un.mono (subset_insert ..))
    have count := card_union_add_card_inter e (vertices F)
    rw [un e (mem_insert_self ..)] at count
    rw [vertices_insert,card_insert_of_notMem fresh,Nat.mul_succ]
    omega

theorem Chain.realizes (h : Chain t A B) (un : Uniform B (d+t)) (start : (vertices A).card≤d*A.card+t)
    {a : ℕ} (pos : 0<a) (lo : A.card≤a) (hi : a≤B.card) : Realizes B d t a := by
  induction h with
  | refl => exact ⟨pos,A,Subset.rfl,le_antisymm lo hi,le_antisymm lo hi ▸ start⟩
  | @add F e old fresh touch ih =>
    by_cases last : a=(insert e F).card
    · subst a; exact ⟨pos,_,Subset.rfl,rfl,(old.add fresh touch).span un start⟩
    rw [card_insert_of_notMem fresh] at last hi
    obtain ⟨_,U,sub,size,span⟩ := ih (un.mono (subset_insert ..)) (by omega)
    exact ⟨pos,U,sub.trans (subset_insert ..),size,span⟩

end
end BrownErdosSos.EvenUpper
