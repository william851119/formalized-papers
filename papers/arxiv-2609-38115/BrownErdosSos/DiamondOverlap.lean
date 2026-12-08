import BrownErdosSos.DiamondAnchor
import BrownErdosSos.DiamondSparse

namespace BrownErdosSos.EvenUpper
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {H : Graph V} {t d k : ℕ} {P Q : Run V}

theorem Legal.diamond_info (h : Legal H t P) (un : Uniform H (d+t)) :
    P.diamond.card=2 ∧ (vertices P.diamond).card=d*2+t ∧ P.diamond⊆P.all := by
  induction h with
  | @root a b ha hb ne meet =>
    have eq := card_union_add_card_inter b a
    rw [meet,un _ hb,un _ ha] at eq
    simp only [Run.diamond,Run.root_all,card_pair ne,vertices_insert,vertices_singleton,
      Finset.Subset.refl,and_true,true_and]; omega
  | step old add ih =>
    exact ⟨ih.1,ih.2.1,ih.2.2.trans (afterStep ..)⟩
where afterStep (P : Run V) (e f : Finset V) : P.all⊆(P.step e f).all := by
        rw [Run.step_all]; exact (subset_insert ..).trans (subset_insert ..)

theorem realize_mono {A B : Graph V} (sub : A⊆B) {a : ℕ} (h : Realizes A d t a) : Realizes B d t a := by
  obtain ⟨p,U,us,sc,vc⟩ := h
  exact ⟨p,U,us.trans sub,sc,vc⟩

theorem overlap_sizes (hp : Legal H t P) (hq : Legal H t Q) (un : Uniform H (d+t))
    (hit : (P.all∩Q.all).Nonempty) {a : ℕ} (pos : 0<a) (hi : a≤(P.all∪Q.all).card) :
    Realizes (P.all∪Q.all) d t a := by
  by_cases p : a≤P.all.card
  · exact realize_mono subset_union_left (hp.all_growth.realizes (un.mono hp.inside) pos p)
  by_cases q : a≤Q.all.card
  · exact realize_mono subset_union_right (hq.all_growth.realizes (un.mono hq.inside) pos q)
  obtain ⟨x,xq,A,xa,ak,capA,ga,pa⟩ := hp.anchor hit
  have meet : (Q.all∩{x}).Nonempty := ⟨x,mem_inter.mpr ⟨xq,mem_singleton_self _⟩⟩
  obtain ⟨y,yx,B,yb,_,capB,gb,pb⟩ := hq.anchor meet
  obtain rfl := mem_singleton.mp yx
  have common : A∩B={y} := by
    apply Subset.antisymm
    · rw [← ak]; exact inter_subset_inter_left pb.sub
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨xa,yb⟩)
  have sum := card_union_add_card_inter A B
  rw [common,card_singleton] at sum
  have smallA := ga.span (un.mono (pa.sub.trans hp.inside))
  have smallB := gb.span (un.mono (pb.sub.trans hq.inside))
  have commonV := card_le_card (subset_inter (edge_subset_vertices xa) (edge_subset_vertices yb))
  rw [un _ (hq.inside xq)] at commonV
  have span := card_union_add_card_inter (vertices A) (vertices B)
  have mul := congrArg (d*·) sum
  simp only [Nat.mul_add,Nat.mul_one] at mul
  have v : (vertices (A∪B)).card≤d*(A∪B).card+t := by rw [vertices_union]; omega
  have s1 := hp.total_size
  have s2 := hq.total_size
  exact (pa.combine pb).realizes (un.mono (union_subset hp.inside hq.inside)) v pos (by omega) hi

/-- Claim 2.10. Distinct starting diamonds can share at most one edge
across their runs. In the one-edge case every intermediate size is realized. -/
theorem claim2_10 (hp : Legal H t P) (hq : Legal H t Q) (diff : P.diamond≠Q.diamond)
    (un : Uniform H (d+t)) (hk : 0<k) (free : Free H (d*k+t) k) (clean : Clean H d t k) :
    (P.all∩Q.all).card≤1 ∧ ((P.all∩Q.all).card=1 → ∀a,0<a → a≤(P.all∪Q.all).card →
      Realizes (P.all∪Q.all) d t a) := by
  refine ⟨?_,fun eq a pos hi=>overlap_sizes hp hq un (card_pos.mp (by omega)) pos hi⟩
  by_contra! many
  let I := P.all∩Q.all
  have non : I.Nonempty := card_pos.mp (Nat.zero_lt_of_lt many)
  have left := claim2_9_one hp un hk free clean I inter_subset_left non
  have right := claim2_9_one hq un hk free clean I inter_subset_right non
  have strict : d*I.card+t<(vertices I).card := by
    refine lt_of_le_of_ne left.1 ?_
    intro eq
    have sub := (left.2 many eq.symm).trans (inter_subset_right : I⊆Q.all)
    have pInfo := hp.diamond_info un
    have qInfo := hq.diamond_info un
    have Dnon := card_pos.mp (show 0<P.diamond.card by omega)
    have inc := (claim2_9_one hq un hk free clean P.diamond sub Dnon).2
      (by omega) (by rw [pInfo.1,pInfo.2.1])
    exact diff (eq_of_subset_of_card_le inc (by rw [pInfo.1,qInfo.1])).symm
  let U := P.all∪Q.all
  have inside : U⊆H := union_subset hp.inside hq.inside
  have realized := fun a (p : 0<a) (le : a≤U.card)=>overlap_sizes hp hq un non p le
  have small : U.card<k := by
    by_contra! large
    obtain ⟨_,B,sub,sz,sp⟩ := realized k hk large
    exact sp.not_gt (free _ (sub.trans inside) sz)
  have l := (hp.all_growth.tight hp.inside un hk free clean).2
  have r := (hq.all_growth.tight hq.inside un hk free clean).2
  have ev := congrArg (d*·) (card_union_add_card_inter P.all Q.all)
  change d*(U.card+I.card)=_ at ev
  simp only [Nat.mul_add] at ev
  have common := card_le_card (subset_inter (vertices_mono (inter_subset_left : I⊆P.all))
    (vertices_mono (inter_subset_right : I⊆Q.all)))
  change (vertices I).card≤(vertices P.all∩vertices Q.all).card at common
  have bal := card_union_add_card_inter (vertices P.all) (vertices Q.all)
  rw [← vertices_union,l,r] at bal
  change (vertices U).card+_=_ at bal
  have nonempty : 0<U.card := (card_pos.mpr hp.all_growth.nonempty).trans_le (card_le_card subset_union_left)
  have rem := remSize_spec hk nonempty
  exact clean U inside ⟨nonempty,small,by omega,realized _ rem.1 rem.2.1⟩

end
end BrownErdosSos.EvenUpper
