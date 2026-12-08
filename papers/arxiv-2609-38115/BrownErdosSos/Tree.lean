import BrownErdosSos.Components
import Mathlib.Tactic.Ring

namespace BrownErdosSos
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {H B : Graph V} {d t k : ℕ}

theorem mem_shadow {p : Finset V} : p∈shadow B t ↔ ∃ e∈B,p⊆e ∧ p.card=t := by
  simp [shadow]

@[simp] theorem shadow_singleton (e : Finset V) (t : ℕ) :
    shadow ({e} : Graph V) t=e.powersetCard t := by simp [shadow]

@[simp] theorem shadow_insert (e : Finset V) (B : Graph V) (t : ℕ) :
    shadow (insert e B) t=e.powersetCard t ∪ shadow B t := by simp [shadow]

/-- Each new edge meets the earlier union in exactly its intersection
with its chosen parent, a t-set. -/
theorem tree_attachment {e p : Finset V} (conn : TConnected t B)
    (parent : p∈B) (fresh : e∉B) (touch : t≤(e∩p).card)
    (sub : insert e B⊆H) (un : Uniform H (d+t)) (hk : 0<k)
    (free : Free H (d*k+t) k) (clean : Clean H d t k) :
    (e∩p).card=t ∧ e∩vertices B=e∩p := by
  have before := (conn.tight ((subset_insert ..).trans sub) un hk free clean).2
  have after := ((conn.attach parent fresh touch).tight sub un hk free clean).2
  rw [vertices_insert,card_insert_of_notMem fresh,Nat.mul_succ] at after
  have count := card_union_add_card_inter e (vertices B)
  rw [un e (sub (mem_insert_self ..)),before,after] at count
  have inc : e∩p⊆e∩vertices B := inter_subset_inter_left (edge_subset_vertices parent)
  have le := card_le_card inc
  exact ⟨by omega,(eq_of_subset_of_card_le inc (by omega)).symm⟩

theorem attachment_shadows {e p : Finset V} (parent : p∈B)
    (size : (e∩p).card=t) (meet : e∩vertices B=e∩p) :
    e.powersetCard t ∩ shadow B t={e∩p} := by
  ext q
  rw [mem_inter,mem_singleton]
  constructor
  · rintro ⟨qe,qb⟩
    obtain ⟨qsub,qsize⟩ := mem_powersetCard.mp qe
    obtain ⟨a,ab,qa,_⟩ := mem_shadow.mp qb
    apply eq_of_subset_of_card_le
    · rw [← meet]; exact subset_inter qsub (qa.trans (edge_subset_vertices ab))
    · omega
  · rintro rfl
    exact ⟨mem_powersetCard.mpr ⟨inter_subset_left,size⟩,
      mem_shadow.mpr ⟨p,parent,inter_subset_right,size⟩⟩

theorem TConnected.shadow_count (conn : TConnected t B) (sub : B⊆H)
    (un : Uniform H (d+t)) (hk : 0<k) (free : Free H (d*k+t) k) (clean : Clean H d t k) :
    (shadow B t).card = B.card*((d+t).choose t-1)+1 := by
  have pos := Nat.choose_pos (show t≤d+t by omega)
  induction conn with
  | one e =>
    rw [shadow_singleton,card_powersetCard,un e (sub (mem_singleton_self _))]
    simp only [card_singleton,one_mul]; omega
  | @attach B e p old parent fresh touch ih =>
    have count := ih ((subset_insert ..).trans sub)
    obtain ⟨size,meet⟩ := tree_attachment old parent fresh touch sub un hk free clean
    have acc := card_union_add_card_inter (e.powersetCard t) (shadow B t)
    rw [attachment_shadows parent size meet,card_singleton,card_powersetCard,
      un e (sub (mem_insert_self ..)),count] at acc
    rw [shadow_insert,card_insert_of_notMem fresh,Nat.succ_mul]
    omega

/-- The crossing t-set at an attachment meets the new edge outside the
old vertex set and meets the parent outside the new edge. -/
theorem exists_crossing {e p : Finset V} (ht : 2≤t) (hd : 0<d)
    (re : e.card=d+t) (rp : p.card=d+t) (size : (e∩p).card=t)
    (meet : e∩vertices B=e∩p) :
    ∃ q : Finset V,q.card=t ∧ q⊆e∪p ∧ ¬q⊆vertices B ∧ ¬q⊆e := by
  obtain ⟨S,ss,sc⟩ := exists_subset_card_eq (s:=e∩p) (show t-2≤(e∩p).card by omega)
  obtain ⟨x,hx⟩ := sdiff_nonempty_of_card_lt_card (s:=e∩p) (t:=e) (by omega)
  obtain ⟨y,hy⟩ := sdiff_nonempty_of_card_lt_card (s:=e∩p) (t:=p) (by omega)
  obtain ⟨xe,xI⟩ := mem_sdiff.mp hx
  obtain ⟨yp,yI⟩ := mem_sdiff.mp hy
  have xo : x∉vertices B := fun h=>xI (meet ▸ mem_inter.mpr ⟨xe,h⟩)
  have yo : y∉e := fun h=>yI (mem_inter.mpr ⟨h,yp⟩)
  have xy : x≠y := fun eq=>yo (eq ▸ xe)
  refine ⟨insert x (insert y S),?_,?_,fun h=>xo (h (mem_insert_self ..)),
    fun h=>yo (h (mem_insert_of_mem (mem_insert_self ..)))⟩
  · rw [card_insert_of_notMem (by simp [xy,show x∉S from fun h=>xI (ss h)]),
      card_insert_of_notMem (fun h=>yI (ss h)),sc]; omega
  · exact insert_subset (mem_union_left _ xe) (insert_subset (mem_union_right _ yp)
      ((ss.trans inter_subset_left).trans subset_union_left))

end
end BrownErdosSos
