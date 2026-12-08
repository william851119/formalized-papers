import BoxDichotomy.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

namespace BoxDichotomy.Intervals
open Finset
open scoped Classical
noncomputable section

def Avoids {X Y : Type*} (R : X→Y→Prop) (s t : ℕ) :=
  ¬∃ S : Finset X,∃ T : Finset Y,S.card=s ∧ T.card=t ∧ ∀x∈S,∀y∈T,R x y

variable {m s t : ℕ} {Y : Type*} [Fintype Y]

/-- An incidence can touch both neighboring blocks only if its interval contains the whole current block. -/
def middle (R : Fin m→Y→Prop) (s : ℕ) (i : Fin m) (y : Y) :=
  ∃ a c : Fin m,R a y ∧ R c y ∧ a.val/s<i.val/s ∧ i.val/s<c.val/s

theorem block_size (s : ℕ) (hs : 0<s) (z : ℕ) :
    (univ.filter (fun i : Fin m=>i.val/s=z)).card ≤ s := by
  let S := univ.filter fun i : Fin m=>i.val/s=z
  let f (i : S) : Fin s := ⟨i.val.val%s,Nat.mod_lt _ hs⟩
  have inj : Function.Injective f := by
    intro i j eq
    have a := (mem_filter.mp i.prop).2
    have b := (mem_filter.mp j.prop).2
    have e : i.val.val%s=j.val.val%s := congrArg Fin.val eq
    have di := Nat.mod_add_div i.val.val s
    have dj := Nat.mod_add_div j.val.val s
    rw [a] at di; rw [b] at dj
    exact Subtype.ext (Fin.ext (by omega))
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f inj

private theorem in_full_block (i c : Fin m) (hs : 0<s) (room : i.val/s<c.val/s) :
    ∃ S : Finset (Fin m),S.card=s ∧ ∀x∈S,x.val/s=i.val/s := by
  have fit : (i.val/s+1)*s≤m := (Nat.mul_le_mul_right s room).trans ((Nat.div_mul_le_self c.val s).trans c.isLt.le)
  let f (j : Fin s) : Fin m := ⟨i.val/s*s+j.val,by have := j.isLt; rw [Nat.add_mul,Nat.one_mul] at fit; omega⟩
  let e : Fin s ↪ Fin m := ⟨f,fun j k eq=>Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))⟩
  refine ⟨univ.map e,by simp,?_⟩
  intro x hx
  obtain ⟨j,_,rfl⟩ := mem_map.mp hx
  change (i.val/s*s+j.val)/s=i.val/s
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ hs,Nat.div_eq_of_lt j.isLt,Nat.zero_add]

theorem middle_degree (R : Fin m→Y→Prop) (hs : 0<s) (ht : 0<t)
    (conv : ∀y (a b c : Fin m),R a y→R c y→a≤b→b≤c→R b y)
    (free : Avoids R s t) (i : Fin m) : (univ.filter (middle R s i)).card≤t-1 := by
  classical
  by_contra! no
  obtain ⟨T,sub,tc⟩ := exists_subset_card_eq (show t≤(univ.filter (middle R s i)).card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (tc ▸ ht : 0<T.card)
  obtain ⟨_,c,_,_,_,hr⟩ := (mem_filter.mp (sub hy)).2
  obtain ⟨S,sc,group⟩ := in_full_block i c hs hr
  apply free
  refine ⟨S,T,sc,tc,?_⟩
  intro x hx h hh
  obtain ⟨a,b,l,r,lo,up⟩ := (mem_filter.mp (sub hh)).2
  apply conv h a x b l r
  · apply le_of_not_gt
    intro bad
    have hdiv := Nat.div_le_div_right (c:=s) (show x.val≤a.val from bad.le)
    rw [group x hx] at hdiv
    omega
  · apply le_of_not_gt
    intro bad
    have hdiv := Nat.div_le_div_right (c:=s) (show b.val≤x.val from bad.le)
    rw [group x hx] at hdiv
    omega

omit [Fintype Y] in
theorem boundary_degree (R : Fin m→Y→Prop) (hs : 0<s) (y : Y) :
    (univ.filter fun i=>R i y ∧ ¬middle R s i y).card≤2*s := by
  classical
  let S := univ.filter fun i=>R i y
  by_cases ne : S.Nonempty
  · let a := S.min' ne
    let c := S.max' ne
    have subset : (univ.filter fun i=>R i y ∧ ¬middle R s i y) ⊆
        (univ.filter fun i : Fin m=>i.val/s=a.val/s) ∪ (univ.filter fun i : Fin m=>i.val/s=c.val/s) := by
      intro i mem
      obtain ⟨hit,off⟩ := (mem_filter.mp mem).2
      have inside : i∈S := mem_filter.mpr ⟨mem_univ _,hit⟩
      have ha : a≤i := min'_le _ _ inside
      have hc : i≤c := le_max' _ _ inside
      have lower : a.val/s≤i.val/s := Nat.div_le_div_right ha
      have upper : i.val/s≤c.val/s := Nat.div_le_div_right hc
      simp only [mem_union,mem_filter,mem_univ,true_and]
      by_contra! bad
      exact off ⟨a,c,(mem_filter.mp (min'_mem S ne)).2,(mem_filter.mp (max'_mem S ne)).2,by omega,by omega⟩
    exact (card_le_card subset).trans ((card_union_le ..).trans (by
      have h := Nat.add_le_add (block_size (m:=m) s hs (a.val/s)) (block_size (m:=m) s hs (c.val/s))
      simpa only [two_mul] using h))
  · have empty : (univ.filter fun i=>R i y ∧ ¬middle R s i y)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun i h=>ne ⟨i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩⟩
    simp [empty]
end
end BoxDichotomy.Intervals
