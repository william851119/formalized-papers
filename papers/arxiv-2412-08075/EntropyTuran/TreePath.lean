import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace EntropyTuran.Tree
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} (G : SimpleGraph V)

def pathEdges (n : ℕ) : Fin n ≃ (pathGraph (n+1)).edgeSet := by
  let f (j : Fin n) : (pathGraph (n+1)).edgeSet :=
    ⟨s(j.castSucc,j.succ),pathGraph_adj.mpr (Or.inl rfl)⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro j l eq
    have same : (j.castSucc,j.succ)=(l.castSucc,l.succ) ∨ (j.castSucc,j.succ)=(l.succ,l.castSucc) :=
      Sym2.mk_eq_mk_iff.mp (congrArg Subtype.val eq)
    rcases same with a|b
    · exact Fin.ext (congrArg (fun p : Fin (n+1)×Fin (n+1)=>p.1.val) a)
    · have left := congrArg (fun p : Fin (n+1)×Fin (n+1)=>p.1.val) b
      have right := congrArg (fun p : Fin (n+1)×Fin (n+1)=>p.2.val) b
      simp only [Fin.val_castSucc,Fin.val_succ] at left right; omega
  · rintro ⟨z,hz⟩
    induction z using Sym2.inductionOn with
    | _ a b =>
      change (pathGraph (n+1)).Adj a b at hz
      rcases pathGraph_adj.mp hz with h|h
      · let j : Fin n := ⟨a.val,by omega⟩
        refine ⟨j,Subtype.ext ?_⟩
        change s(j.castSucc,j.succ)=s(a,b)
        exact congrArg₂ Sym2.mk (Fin.ext rfl) (Fin.ext h)
      · let j : Fin n := ⟨b.val,by omega⟩
        refine ⟨j,Subtype.ext ?_⟩
        change s(j.castSucc,j.succ)=s(a,b)
        exact (congrArg₂ Sym2.mk (Fin.ext (show j.val=b.val from rfl)) (Fin.ext h)).trans (Sym2.eq_swap ..)

theorem path_tree (n : ℕ) : (pathGraph (n+1)).IsTree := by
  apply isTree_iff_connected_and_card.mpr
  refine ⟨pathGraph_connected n,?_⟩
  rw [←Nat.card_congr (pathEdges n),Nat.card_fin,Nat.card_fin]

/-- A walk of order ℓ has ℓ vertices, hence ℓ−1 successive adjacency tests. -/
def WalkOfOrder (ℓ : ℕ) := {f : Fin ℓ→V // ∀i j,i.val+1=j.val→G.Adj (f i) (f j)}

def walkHom (ℓ : ℕ) : (pathGraph ℓ →g G) ≃ WalkOfOrder G ℓ where
  toFun h := ⟨h,fun _ _ eq=>h.map_rel' (pathGraph_adj.mpr (Or.inl eq))⟩
  invFun f := ⟨f.val,by
    intro i j h
    rcases pathGraph_adj.mp h with eq|eq
    · exact f.prop _ _ eq
    · exact (f.prop _ _ eq).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

def oneWalk : WalkOfOrder G 1 ≃ V where
  toFun f := f.val 0
  invFun v := ⟨fun _=>v,by intro i j h; omega⟩
  left_inv f := Subtype.ext (funext fun i=>congrArg f.val (Subsingleton.elim 0 i))
  right_inv _ := rfl

def twoWalk : WalkOfOrder G 2 ≃ G.Dart where
  toFun f := ⟨(f.val 0,f.val 1),f.prop 0 1 rfl⟩
  invFun z := ⟨fun i=>if i.val=0 then z.fst else z.snd,by
    intro i j h
    have hi : i.val=0 := by omega
    have hj : j.val≠0 := by omega
    simp [hi,hj,z.adj]⟩
  left_inv f := by apply Subtype.ext; funext i; fin_cases i <;> rfl
  right_inv _ := rfl

theorem walks_one : Nat.card (WalkOfOrder G 1)=Nat.card V := Nat.card_congr (oneWalk G)
theorem walks_two [Fintype V] [DecidableRel G.Adj] :
    Nat.card (WalkOfOrder G 2)=2*G.edgeFinset.card := by
  rw [Nat.card_congr (twoWalk G),Nat.card_eq_fintype_card,G.dart_card_eq_twice_card_edges]

end
end EntropyTuran.Tree
