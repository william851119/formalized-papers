import GraphPolyNormal.ChordalFactors
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace GraphPolyNormal.Chromatic
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*} (G : SimpleGraph V)

/-- One induced path of length at least two in a cycle. -/
structure Arm (a b : V) where
  length : ℕ
  long : 2≤length
  node : Fin (length+1) ↪ V
  start : node 0=a
  finish : node (Fin.last length)=b
  edges : ∀ i j,G.Adj (node i) (node j) ↔ i.val+1=j.val ∨ j.val+1=i.val

def Arm.Internal {G : SimpleGraph V} {a b : V} (P : Arm G a b) (x : V) : Prop :=
  ∃ i : Fin (P.length + 1), (0 : ℕ) < i.val ∧ i.val < P.length ∧ P.node i = x

/-- Two induced paths of length at least two form an induced cycle precisely
when their interiors are disjoint and no edge joins those interiors. -/
def Chordal : Prop := ∀ a b (P Q : Arm G a b),
  ∃x y,P.Internal x ∧ Q.Internal y ∧ (x=y ∨ G.Adj x y)

def Linked (S : Finset V) : Prop := (G.induce (S:Set V)).Preconnected
def Touch (x : V) (S : Finset V) : Prop := ∃y∈S,G.Adj x y

theorem linked_single (v : V) : Linked G {v} := by
  intro x y
  have : x=y := Subtype.ext ((mem_singleton.mp x.prop).trans (mem_singleton.mp y.prop).symm)
  exact this ▸ Reachable.refl _

variable [DecidableEq V]
theorem linked_add {S : Finset V} (h : Linked G S) {x : V} (touch : Touch G x S) :
    Linked G (insert x S) := by
  obtain ⟨w,hw,edge⟩:=touch
  let inc : (S:Set V) ⊆ (↑(insert x S):Set V) := fun _ hv=>mem_insert_of_mem hv
  let base : (↑(insert x S):Set V) := ⟨w,mem_insert_of_mem hw⟩
  have reaches (u : (↑(insert x S):Set V)) : (G.induce _).Reachable u base := by
    rcases mem_insert.mp u.prop with eq|old
    · have h : G.Adj u.val w := by rw [eq]; exact edge
      exact (show (G.induce _).Adj u base from h).reachable
    · exact (h ⟨u.val,old⟩ ⟨w,hw⟩).map (G.induceHomOfLE inc).toHom
  exact fun a b=>(reaches a).trans (reaches b).symm

theorem arm_from_region {S : Finset V} (connected : Linked G S) {a b : V}
    (ab : a≠b) (far : ¬G.Adj a b) (ta : Touch G a S) (tb : Touch G b S) :
    ∃P:Arm G a b, ∀z,P.Internal z→z∈S := by
  let T := insert a (insert b S)
  let a' : (T:Set V) := ⟨a,mem_insert_self ..⟩
  let b' : (T:Set V) := ⟨b,mem_insert_of_mem (mem_insert_self ..)⟩
  have larger := linked_add G (linked_add G connected tb)
    (show Touch G a (insert b S) from ta.imp (fun x ⟨hx,h⟩=>⟨mem_insert_of_mem hx,h⟩))
  obtain ⟨p,path,d⟩ := (larger a' b').exists_path_of_dist
  let walkNode (i : Fin (p.length+1)) := p.getVert i.val
  have layer (i : Fin (p.length+1)) : (G.induce (T:Set V)).dist a' (walkNode i)=i.val := by
    rw [←length_eq_dist_of_subwalk d (p.isSubwalk_take i.val),p.take_length,inf_eq_left.mpr (by omega)]
  have inject : Function.Injective (fun i=>(walkNode i).val) := by
    intro i j eq
    have e : walkNode i=walkNode j := Subtype.ext eq
    exact Fin.ext ((layer i).symm.trans (e ▸ layer j))
  have long : 2≤p.length := by
    by_contra! small
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : p.length≤1) with h|h
    · apply ab; exact congrArg Subtype.val (p.eq_of_length_eq_zero h)
    · apply far; exact (dist_eq_one_iff_adj (G:=G.induce (T:Set V))).mp (d.symm.trans h)
  let P : Arm G a b :=
    { length := p.length, long := long, node := ⟨_,inject⟩
      start := congrArg Subtype.val p.getVert_zero, finish := congrArg Subtype.val p.getVert_length
      edges := by
        intro i j
        constructor
        · intro e
          have ed : (G.induce (T:Set V)).Adj (walkNode i) (walkNode j) := e
          have diff := ed.diff_dist_adj (u:=a')
          rw [layer i,layer j] at diff
          have neq : i.val≠j.val := fun h=>e.ne (congrArg (fun z=>(walkNode z).val) (Fin.ext h))
          omega
        · rintro (inc|dec)
          · change G.Adj (p.getVert i.val).val (p.getVert j.val).val
            rw [←inc]; exact p.adj_getVert_succ (by omega)
          · change G.Adj (p.getVert i.val).val (p.getVert j.val).val
            rw [←dec]; exact (p.adj_getVert_succ (by omega)).symm }
  refine ⟨P,?_⟩
  rintro z ⟨i,ipos,ilast,rfl⟩
  have hm : P.node i∈insert a (insert b S) := (walkNode i).prop
  rcases mem_insert.mp hm with h|h
  · have eq := P.node.injective (h.trans P.start.symm)
    rw [eq,Fin.val_zero] at ipos
    exact (Nat.lt_irrefl 0 ipos).elim
  · rcases mem_insert.mp h with h|h
    · have eq := P.node.injective (h.trans P.finish.symm)
      have := congrArg Fin.val eq; simp at this; omega
    · exact h

end
end GraphPolyNormal.Chromatic
