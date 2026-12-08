import BrownErdosSos.PackingMinimal
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace BrownErdosSos.Packing
open Finset
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] {r t k : ℕ} {S : Seed V r t} {M : Finset (V ↪ W)}

def labels (M : Finset (V ↪ W)) := M.biUnion supportOf

theorem local_labels (A : Graph W) (S : Seed V r t) (Q : Finset (V ↪ W)) :
    vertices (slice A S Q)⊆labels Q := by
  intro x hx
  obtain ⟨e,he,xe⟩ := mem_vertices.mp hx
  obtain ⟨f,hf,ef⟩ := mem_biUnion.mp he
  exact mem_biUnion.mpr ⟨f,hf,support_contains (S:=S) inter_subset_right (mem_vertices.mpr ⟨e,ef,xe⟩)⟩

/-- Split the new labels into those in the witnessing configuration and the unused
labels of each additional copy. This is inequality (3.1) of the packing proof. -/
theorem new_label_count (A : Graph W) (S : Seed V r t) (M Q : Finset (V ↪ W)) :
    (labels M\labels Q).card+(vertices (slice A S Q)).card+
      (∑f∈M\Q,(vertices (portion A S f)).card) ≤
      (vertices A).card+(M\Q).card*Fintype.card V := by
  let T := M\Q
  let X := vertices A
  let U := vertices (slice A S Q)
  let H (f : V ↪ W) := vertices (portion A S f)
  have ux : U⊆X := vertices_mono (by rw [slice_eq]; exact inter_subset_left)
  have localSub (f : V ↪ W) : H f⊆supportOf f := support_contains (S:=S) inter_subset_right
  have contain : labels M\labels Q ⊆ (X\U)∪T.biUnion (fun f=>supportOf f\H f) := by
    intro x hx
    obtain ⟨hm,notQ⟩ := mem_sdiff.mp hx
    obtain ⟨f,hf,xf⟩ := mem_biUnion.mp hm
    by_cases part : x∈H f
    · have xA : x∈X := vertices_mono (show portion A S f⊆A from inter_subset_left) part
      exact mem_union_left _ (mem_sdiff.mpr ⟨xA,fun h=>notQ (local_labels A S Q h)⟩)
    · have outside : f∉Q := fun fq=>notQ (mem_biUnion.mpr ⟨f,fq,xf⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨f,mem_sdiff.mpr ⟨hf,outside⟩,mem_sdiff.mpr ⟨xf,part⟩⟩)
  have c := (card_le_card contain).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_biUnion_le ..) _))
  have eq1 : (X\U).card+U.card=X.card := card_sdiff_add_card_eq_card ux
  have eq2 : (∑f∈T,(supportOf f\H f).card)+(∑f∈T,(H f).card)=T.card*Fintype.card V := by
    rw [←sum_add_distrib]
    calc _ = ∑_f∈T,Fintype.card V := sum_congr rfl (fun f _=>(card_sdiff_add_card_eq_card (localSub f)).trans (by simp [supportOf]))
         _ = _ := by simp
  change (labels M\labels Q).card+U.card+(∑f∈T,(H f).card)≤X.card+T.card*Fintype.card V
  omega

theorem slice_all {A : Graph W} (sub : A⊆combined S.E M) : slice A S M=A := by
  rw [slice_eq,inter_eq_left.mpr sub]

theorem omitted_copy_small {A : Graph W} {f : V ↪ W} (match' : Matches S M) (fit : t≤r)
    (alive : ∀g∈M,(portion A S g).Nonempty)
    (hf : f∈M) (two : 2≤M.card) : (portion A S f).card<A.card := by
  obtain ⟨g,hg⟩ := card_pos.mp (show 0<(M.erase f).card by rw [card_erase_of_mem hf]; omega)
  obtain ⟨ne,gM⟩ := mem_erase.mp hg
  obtain ⟨e,he⟩ := alive g gM
  have no : e∉portion A S f := fun h=>Finset.disjoint_left.mp (edge_disjoint S fit g f (match' gM hf ne))
    (mem_inter.mp he).2 (mem_inter.mp h).2
  exact card_lt_card (Finset.ssubset_iff_of_subset inter_subset_left |>.mpr ⟨e,(mem_inter.mp he).1,no⟩)

/-- For a minimal conflict of at least three copies, fixing one copy leaves at most
(j-1)(m-t) new vertices. Fixing two or more leaves one fewer than (j-j')(m-t).
These are the precise vertex exponents for conflict degrees and codegrees in [14]. -/
theorem extension_bound (fit : t≤r) (ht : 0<t) (strict : StrictFree S.E (r-t) t k)
    (min' : minimalConflict S k M) (three : 3≤M.card) {Q : Finset (V ↪ W)}
    (proper : Q⊂M) (nz : Q.Nonempty) :
    (labels M\labels Q).card+(if 2≤Q.card then 1 else 0)+(M\Q).card*t ≤
      (M\Q).card*Fintype.card V := by
  obtain ⟨match',A,sub,low,high,tight,mixed⟩ := minimal_mixed min' three
  have alive := all_contribute min' match' sub low high tight mixed
  let T := M\Q
  let m := Fintype.card V
  let a (f : V ↪ W) := (portion A S f).card
  let d := r-t
  have small (f : V ↪ W) (hf : f∈M) : a f<k :=
    (omitted_copy_small match' fit alive hf (by omega)).trans_le high
  have counts : (slice A S Q).card + ∑f∈T,a f=A.card := by
    conv_rhs => rw [←slice_all sub,slice_card A S match' fit]
    rw [slice_card A S (matches_mono match' proper.subset) fit]
    change (∑f∈Q,a f)+(∑f∈M\Q,a f)=∑f∈M,a f
    rw [←sum_union disjoint_sdiff_self_right,union_sdiff_of_subset proper.subset]
  have tail : (∑f∈T,(d*a f+t)) ≤ ∑f∈T,(vertices (portion A S f)).card := by
    apply sum_le_sum
    intro f hf
    have fM : f∈M := (mem_sdiff.mp hf).1
    exact piece_minimum fit ht strict inter_subset_right (alive f fM) (small f fM)
  have lowerPrefix : d*(slice A S Q).card+t+(if 2≤Q.card then 1 else 0)≤(vertices (slice A S Q)).card := by
    by_cases h : 2≤Q.card
    · simpa [h,d] using Nat.succ_le_of_lt (multi_prefix_minimum fit match' min' high alive proper h)
    have one : Q.card=1 := by have := card_pos.mpr nz; omega
    obtain ⟨f,eq⟩ := card_eq_one.mp one
    have hf : f∈M := proper.subset (eq ▸ mem_singleton_self _)
    simpa [eq,slice,d] using piece_minimum fit ht strict (f:=f) (A:=portion A S f) inter_subset_right (alive f hf) (small f hf)
  have lab := new_label_count A S M Q
  have bound := tight.2
  change (vertices A).card≤d*A.card+t at bound
  rw [←counts,Nat.mul_add] at bound
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at tail
  change (labels M\labels Q).card+_+T.card*t≤T.card*m
  change (labels M\labels Q).card+(vertices (slice A S Q)).card+(∑f∈T,(vertices (portion A S f)).card)≤(vertices A).card+T.card*m at lab
  omega

end
end BrownErdosSos.Packing
