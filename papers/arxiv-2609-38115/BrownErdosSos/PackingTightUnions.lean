import BrownErdosSos.PackingDegrees

namespace BrownErdosSos.Packing
open Finset
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] {r t k : ℕ} {S : Seed V r t}
abbrev Family (V W : Type*) := Finset (V ↪ W)

/-- Local sparsity after thinning: each nonempty subfamily of these candidates
uses at least the tree number of ordinary ambient vertices. -/
def Spread (t : ℕ) (P : Family V W) := ∀Q⊆P,Q.Nonempty → (Fintype.card V-t)*Q.card+t≤(labels Q).card
def TreeSize (t : ℕ) (Q : Family V W) := (labels Q).card=(Fintype.card V-t)*Q.card+t
def Dense (t : ℕ) (Q : Family V W) := (labels Q).card<(Fintype.card V-t)*Q.card+t

theorem copy_dimension (S : Seed V r t) (fit : t≤r) : t≤Fintype.card V := by
  obtain ⟨e,he⟩ := S.nonemptyE
  exact fit.trans ((S.uniformE e he) ▸ card_le_univ e)

theorem labels_mono' {A B : Family V W} (sub : A⊆B) : labels A⊆labels B :=
  fun x hx=>by obtain ⟨e,he,v⟩ := mem_biUnion.mp hx; exact mem_biUnion.mpr ⟨e,sub he,v⟩

theorem labels_union' (A B : Family V W) : labels (A∪B)=labels A∪labels B := by
  ext x; simp [labels]; grind

@[simp] theorem labels_singleton (f : V ↪ W) : labels {f}=supportOf f := by simp [labels]
theorem copy_tree (tm : t≤Fintype.card V) (f : V ↪ W) : TreeSize t {f} := by simp [TreeSize,supportOf,tm]

theorem Spread.sub {A B : Family V W} {t} (sp : Spread t B) (inc : A⊆B) : Spread t A :=
  fun _ sub ne=>sp _ (sub.trans inc) ne

/-- Equality of both the candidate- and ambient-vertex inclusion-exclusion bounds. -/
theorem tree_union {A B : Family V W} (sp : Spread t (A∪B))
    (a : TreeSize t A) (b : TreeSize t B) (meet : (A∩B).Nonempty) :
    TreeSize t (A∪B) ∧ TreeSize t (A∩B) ∧ labels A∩labels B=labels (A∩B) := by
  let d := Fintype.card V-t
  have lower := sp (A∪B) Subset.rfl (meet.mono (inter_subset_left.trans subset_union_left))
  have mid := sp (A∩B) (inter_subset_left.trans subset_union_left) meet
  have inside : labels (A∩B)⊆labels A∩labels B :=
    subset_inter (labels_mono' inter_subset_left) (labels_mono' inter_subset_right)
  have near := card_le_card inside
  have n := congrArg (d*·) (card_union_add_card_inter A B)
  simp only [Nat.mul_add] at n
  have v := card_union_add_card_inter (labels A) (labels B)
  rw [←labels_union'] at v
  change (labels A).card=d*A.card+t at a
  change (labels B).card=d*B.card+t at b
  change d*(A∪B).card+t≤_ at lower
  change d*(A∩B).card+t≤_ at mid
  refine ⟨?_,?_,(eq_of_subset_of_card_le inside (by omega)).symm⟩
  · change _=d*(A∪B).card+t
    omega
  · change _=d*(A∩B).card+t
    omega

/-- A conflict of three or more copies is tight, while every proper subset
with at least two copies has strict slack. -/
theorem conflict_tree {C : Family V W} (fit : t≤r) (ht : 0<t)
    (strict : StrictFree S.E (r-t) t k) (bad : minimalConflict S k C) (three : 3≤C.card)
    (sp : Spread t C) : TreeSize t C ∧ ∀A⊂C,2≤A.card→¬TreeSize t A := by
  let d := Fintype.card V-t
  have room := copy_dimension S fit
  have ext (A : Family V W) (sub : A⊂C) (pos : A.Nonempty) :=
    extension_bound fit ht strict bad three sub pos
  have budget (A : Family V W) :
      (C\A).card*Fintype.card V=d*(C\A).card+(C\A).card*t := by
    dsimp only [d]
    rw [Nat.mul_comm (Fintype.card V-t),←Nat.mul_add,Nat.sub_add_cancel room]
  obtain ⟨f,hf⟩ := card_pos.mp (by omega : 0<C.card)
  have sf : {f}⊆C := singleton_subset_iff.mpr hf
  have proper : {f}⊂C := Finset.ssubset_iff_subset_ne.mpr ⟨sf,fun eq=>by have z := congrArg card eq; simp at z; omega⟩
  have first := ext _ proper (singleton_nonempty f)
  rw [budget,card_sdiff_of_subset sf,card_singleton] at first
  have v := card_sdiff_add_card_eq_card (labels_mono' sf)
  have lower := sp C Subset.rfl ⟨f,hf⟩
  have one := copy_tree room f
  change (labels {f}).card=d*({f}:Family V W).card+t at one
  rw [card_singleton,Nat.mul_one] at one
  have dc : d*C.card=d*(C.card-1)+d := by rw [←Nat.mul_succ,show (C.card-1).succ=C.card by omega]
  have val : TreeSize t C := by
    change _=d*C.card+t
    change d*C.card+t≤_ at lower
    omega
  refine ⟨val,?_⟩
  intro A sub two tight
  have estimate := ext A sub (card_pos.mp (by omega))
  rw [budget A,if_pos two,card_sdiff_of_subset sub.subset] at estimate
  have n := card_sdiff_add_card_eq_card (labels_mono' sub.subset)
  have combine : d*(C.card-A.card)+d*A.card=d*C.card := by
    rw [←Nat.mul_add,Nat.sub_add_cancel (card_le_card sub.subset)]
  change (labels A).card=d*A.card+t at tight
  change (labels C).card=d*C.card+t at val
  omega

theorem conflict_inside {P A C : Family V W} (sp : Spread t P) (ap : A⊆P) (cp : C⊆P)
    (a : TreeSize t A) (c : TreeSize t C)
    (proper : ∀B⊂C,2≤B.card→¬TreeSize t B) :
    C⊆A ∨ (A∩C).card≤1 := by
  by_cases sub : C⊆A
  · exact Or.inl sub
  right
  by_contra! two
  have ac : A∩C ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right,fun eq=>sub (eq ▸ inter_subset_left)⟩
  exact proper _ ac two ((tree_union (sp.sub (union_subset ap cp)) a c (card_pos.mp (by omega))).2.1)

theorem no_straddling {A B C : Family V W} (sp : Spread t (A∪B))
    (a : TreeSize t A) (b : TreeSize t B) (sub : C⊆A∪B) (three : 3≤C.card)
    (c : TreeSize t C) (proper : ∀P⊂C,2≤P.card→¬TreeSize t P) :
    C⊆A ∨ C⊆B := by
  rcases conflict_inside sp subset_union_left sub a c proper with inc|smallA
  · exact Or.inl inc
  rcases conflict_inside sp subset_union_right sub b c proper with inc|smallB
  · exact Or.inr inc
  have all : C⊆(A∩C)∪(B∩C) := by
    intro x h
    exact (mem_union.mp (sub h)).elim (fun a=>mem_union_left _ (mem_inter.mpr ⟨a,h⟩))
      (fun b=>mem_union_right _ (mem_inter.mpr ⟨b,h⟩))
  have le := (card_le_card all).trans (card_union_le ..)
  omega

end
end BrownErdosSos.Packing
