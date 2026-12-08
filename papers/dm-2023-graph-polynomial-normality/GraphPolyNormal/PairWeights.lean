import GraphPolyNormal.PairComponents
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace GraphPolyNormal.Indep
open Finset SimpleGraph Complex
open scoped Classical ComplexConjugate
noncomputable section
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}

def value (G : SimpleGraph V) (S : Finset V) (z : ℂ) := ∑a∈independentSets G S,z^a.card
def weight (z : ℂ) (a : Pair V) := z^a.1.card * (conj z)^a.2.card
def imbalance (a : Pair V) : ℂ := a.1.card-a.2.card
def pairs (G : SimpleGraph V) (S : Finset V) := independentSets G S ×ˢ independentSets G S

theorem total_right {a : Pair V} (left : a.1∈independentSets G S) (right : a.2∈independentSets G S) :
    (∑u∈active G S a,u.2.card)=(a.2\a.1).card := by
  refine Eq.trans ?_ (total_left (a:=a.swap) right left)
  apply sum_nbij' Prod.swap Prod.swap
  · intro u h; exact mem_filter.mpr ⟨swap_shores.mpr (mem_filter.mp h).1,swap_present.mpr (mem_filter.mp h).2⟩
  · intro u h
    change u.swap∈active G S a.swap.swap
    exact mem_filter.mpr ⟨swap_shores.mpr (mem_filter.mp h).1,swap_present.mpr (mem_filter.mp h).2⟩
  · simp
  · simp
  · simp

theorem total_imbalance {a : Pair V} (ha : a∈pairs G S) :
    (∑u∈active G S a,imbalance u)=imbalance a := by
  obtain ⟨la,ra⟩ := mem_product.mp ha
  rw [imbalance]
  simp only [imbalance,sum_sub_distrib,←Nat.cast_sum,total_left la ra,total_right la ra]
  have eq₁ := card_sdiff_add_card_inter a.1 a.2
  have eq₂ := card_sdiff_add_card_inter a.2 a.1
  rw [inter_comm a.2 a.1] at eq₂
  exact_mod_cast (show ((a.1\a.2).card:ℤ)-(a.2\a.1).card=(a.1.card:ℤ)-a.2.card by omega)

private def extend (u r : Pair V) : Pair V := (u.1∪r.1,u.2∪r.2)
private def rest (u a : Pair V) : Pair V := (a.1\u.1,a.2\u.2)

private theorem outside_disj {H U A : Finset V} (uh : U⊆H) (ao : A⊆outside G S H) : Disjoint U A :=
  Finset.disjoint_left.mpr (fun _ xu xa=>(mem_outside.mp (ao xa)).2.1 (uh xu))

private theorem extend_set {H U A : Finset V} (base : U∈independentSets G S) (uh : U⊆H)
    (alive : A∈independentSets G (outside G S H)) : U∪A∈independentSets G S := by
  obtain ⟨sub,ind⟩ := mem_independentSets.mp base
  obtain ⟨out,other⟩ := mem_independentSets.mp alive
  refine mem_independentSets.mpr ⟨union_subset sub (out.trans (filter_subset ..)),?_⟩
  intro x hx y hy ne edge
  rcases mem_union.mp hx with xu|xa <;> rcases mem_union.mp hy with yu|ya
  · exact ind xu yu ne edge
  · exact (mem_outside.mp (out ya)).2.2 x (uh xu) edge
  · exact (mem_outside.mp (out xa)).2.2 y (uh yu) edge.symm
  · exact other xa ya ne edge

private theorem rest_extend {u r : Pair V} (h : r∈pairs G (outside G S (u.1∪u.2))) : rest u (extend u r)=r := by
  obtain ⟨a,b⟩ := mem_product.mp h
  have l := outside_disj subset_union_left (mem_independentSets.mp a).1
  have m := outside_disj subset_union_right (mem_independentSets.mp b).1
  exact Prod.ext (union_sdiff_cancel_left l) (union_sdiff_cancel_left m)

theorem sum_weight (G : SimpleGraph V) (S : Finset V) (z : ℂ) :
    (∑a∈pairs G S,weight z a)=value G S z*conj (value G S z) := by
  simp only [pairs,sum_product,weight,value,map_sum,map_pow,sum_mul,mul_sum]
  rw [sum_comm]

theorem present_weight (z : ℂ) {u : Pair V} (hu : u∈shores G S) :
    (∑a∈(pairs G S).filter (Present G S u),weight z a)=
      weight z u * (value G (outside G S (u.1∪u.2)) z * conj (value G (outside G S (u.1∪u.2)) z)) := by
  let O := outside G S (u.1∪u.2)
  rw [←sum_weight,mul_sum]
  symm
  apply sum_nbij' (extend u) (rest u)
  · intro r hr
    obtain ⟨al,ar⟩ := mem_product.mp hr
    obtain ⟨⟨ul,ur⟩,-,-⟩ := mem_shores.mp hu
    have eq := rest_extend hr
    refine mem_filter.mpr ⟨mem_product.mpr ⟨extend_set ul subset_union_left al,extend_set ur subset_union_right ar⟩,
      subset_union_left,subset_union_left,?_,?_⟩
    · change (rest u (extend u r)).1⊆_
      rw [eq]; exact (mem_independentSets.mp al).1
    · change (rest u (extend u r)).2⊆_
      rw [eq]; exact (mem_independentSets.mp ar).1
  · intro a ha
    obtain ⟨mem,l,r,lout,rout⟩ := mem_filter.mp ha
    obtain ⟨la,ra⟩ := mem_product.mp mem
    exact mem_product.mpr ⟨mem_independentSets.mpr ⟨lout,(mem_independentSets.mp la).2.mono sdiff_subset⟩,
      mem_independentSets.mpr ⟨rout,(mem_independentSets.mp ra).2.mono sdiff_subset⟩⟩
  · exact fun _ hr=>rest_extend hr
  · intro a ha
    have pr := (mem_filter.mp ha).2
    exact Prod.ext (union_sdiff_of_subset pr.1) (union_sdiff_of_subset pr.2.1)
  · intro r hr
    have lp := outside_disj subset_union_left (mem_independentSets.mp (mem_product.mp hr).1).1
    have rp := outside_disj subset_union_right (mem_independentSets.mp (mem_product.mp hr).2).1
    simp only [extend,weight,card_union_of_disjoint lp,card_union_of_disjoint rp,pow_add]; ring

/-- Removing the distinguished connected component leaves two arbitrary
independent sets outside its closed neighborhood. -/
theorem exchange_identity (G : SimpleGraph V) (S : Finset V) (z : ℂ) :
    (∑a∈pairs G S,imbalance a*weight z a)=
      ∑u∈shores G S,imbalance u*weight z u*
        (value G (outside G S (u.1∪u.2)) z * conj (value G (outside G S (u.1∪u.2)) z)) := by
  calc
    _ = ∑a∈pairs G S,∑u∈shores G S,if Present G S u a then imbalance u*weight z a else 0 := by
      apply sum_congr rfl
      intro a ha
      rw [←total_imbalance ha,sum_mul]
      exact sum_filter ..
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro u hu
      rw [←sum_filter,←mul_sum,present_weight z hu,mul_assoc]

end
end GraphPolyNormal.Indep
