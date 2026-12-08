import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace GraphPolyNormal.Chromatic
open SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) {u v : V} (e : G.Adj u v)
abbrev deleted (G : SimpleGraph V) (u v : V) := G.deleteEdges {s(u,v)}
abbrev Rest (v : V) := {x : V // x≠v}

def merge (x : V) : Rest v := if h:x=v then ⟨u,e.ne⟩ else ⟨x,h⟩
abbrev contracted := G.map (merge G e)

@[simp] theorem merge_self : merge G e v=⟨u,e.ne⟩ := dif_pos rfl
@[simp] theorem merge_val (x : Rest v) : merge G e x.val=x := by simp [merge,x.prop]

private theorem eq_of_merge {x y : V} (h : merge G e x=merge G e y) :
    x=y ∨ (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  by_cases a:x=v <;> by_cases b:y=v <;> simp_all [merge,Subtype.ext_iff]

private theorem edge_deleted {x y : V} (h : G.Adj x y) :
    (deleted G u v).Adj x y ∨ s(x,y)=s(u,v) := by
  by_cases a:s(x,y)=s(u,v)
  · exact .inr a
  · exact .inl (deleteEdges_adj.mpr ⟨h,a⟩)

private theorem lift_agrees (a : (deleted G u v).Coloring (Fin q)) (h : a u=a v) (x : V) :
    a (merge G e x).val=a x := by
  by_cases b:x=v <;> simp [merge,b,h]

/-- The two alternatives for the colors of the endpoints of the deleted edge. -/
def coloringEquiv (q : ℕ) : (deleted G u v).Coloring (Fin q) ≃
    G.Coloring (Fin q) ⊕ (contracted G e).Coloring (Fin q) := by
  let f (a : (deleted G u v).Coloring (Fin q)) : G.Coloring (Fin q) ⊕ (contracted G e).Coloring (Fin q) :=
    if h : a u=a v then .inr (Coloring.mk (fun x=>a x.val) (by
      intro i j edge
      obtain ⟨ij,x,y,adj,rfl,rfl⟩ := edge
      rw [lift_agrees G e a h,lift_agrees G e a h]
      rcases edge_deleted G adj with ok|bad
      · exact a.valid ok
      · rcases Sym2.eq_iff.mp bad with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [merge,e.ne] at ij))
    else .inl (Coloring.mk a (by
      intro i j ij
      rcases edge_deleted G ij with ok|bad
      · exact a.valid ok
      · rcases Sym2.eq_iff.mp bad with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact h
        · exact Ne.symm h))
  let g : G.Coloring (Fin q) ⊕ (contracted G e).Coloring (Fin q) → (deleted G u v).Coloring (Fin q)
    | .inl a=> Coloring.mk a (fun h=>a.valid h.1)
    | .inr b=> Coloring.mk (fun x=>b (merge G e x)) (by
        intro i j edge
        apply b.valid (G.map_adj_apply' edge.1 ?_)
        intro eq
        rcases eq_of_merge G e eq with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact edge.ne h
        · exact (deleteEdges_adj.mp edge).2 rfl
        · exact (deleteEdges_adj.mp edge).2 Sym2.eq_swap)
  refine ⟨f,g,?_,?_⟩
  · intro a; by_cases h : a u=a v
    · dsimp [f]; rw [dif_pos h]; apply DFunLike.ext; intro x
      exact lift_agrees G e a h x
    · dsimp [f]; rw [dif_neg h]; rfl
  · intro a; cases a with
    | inl a=> dsimp [f,g]; split_ifs with h
              · exact False.elim (a.valid e h)
              · rfl
    | inr b=>
      dsimp [f,g]
      rw [dif_pos (by change b (merge G e u)=b (merge G e v); simp [merge,e.ne])]
      congr 1; apply DFunLike.ext; intro x
      change b (merge G e x.val)=b x
      rw [merge_val]

theorem coloring_count [Fintype V] (q : ℕ) :
    Fintype.card ((deleted G u v).Coloring (Fin q))=Fintype.card (G.Coloring (Fin q))+
      Fintype.card ((contracted G e).Coloring (Fin q)) := by
  simpa using Fintype.card_congr (coloringEquiv G e q)

private theorem reach_merge (x : V) : G.Reachable x (merge G e x).val := by
  by_cases h:x=v
  · subst x; simpa using e.symm.reachable
  · simp [merge,h]

private theorem map_reach {x y : V} (h : G.Reachable x y) :
    (contracted G e).Reachable (merge G e x) (merge G e y) := by
  obtain ⟨w⟩:=h
  induction w with
  | nil=>exact .refl _
  | @cons a b c adj _ ih=>
    by_cases eq:merge G e a=merge G e b
    · exact eq ▸ ih
    · exact (G.map_adj_apply' adj eq).reachable.trans ih

private theorem unmap_reach {x y : Rest v} (h : (contracted G e).Reachable x y) :
    G.Reachable x.val y.val := by
  obtain ⟨w⟩:=h
  induction w with
  | nil=>exact .refl _
  | cons adj _ ih=>
    obtain ⟨_,a,b,h,rfl,rfl⟩:=adj
    exact (reach_merge G e a).symm.trans (h.reachable.trans ((reach_merge G e b).trans ih))

theorem contracted_components :
    Nat.card (contracted G e).ConnectedComponent=Nat.card G.ConnectedComponent := by
  apply Nat.card_congr
  refine ⟨Quot.map Subtype.val (fun _ _=>unmap_reach G e),
    Quot.map (merge G e) (fun _ _=>map_reach G e),?_,?_⟩
  · refine Quot.ind (fun x=>?_); change (contracted G e).connectedComponentMk (merge G e x.val)=_
    rw [merge_val]; rfl
  · refine Quot.ind (fun x=>?_); exact ConnectedComponent.sound (reach_merge G e x).symm

omit [DecidableEq V] in
theorem deletion_components [Finite V] :
    Nat.card G.ConnectedComponent ≤ Nat.card (deleted G u v).ConnectedComponent :=
  Nat.card_le_card_of_surjective _ (ConnectedComponent.surjective_map_ofLE (deleteEdges_le ..))

end
end GraphPolyNormal.Chromatic
