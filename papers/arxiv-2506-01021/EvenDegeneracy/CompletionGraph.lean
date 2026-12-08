import EvenDegeneracy.Random.GraphLaw
import Mathlib.Tactic.DeriveFintype

namespace EvenDegeneracy.Completion
open Finset SimpleGraph Random
open scoped Classical
noncomputable section

/-- The revealed vertices, their two private vertices, the four special vertices,
and the unused isolated vertices in the construction of Lemma 6.1. -/
inductive Vertex (I E : Type*) where
  | a (i : I) | x (i : I) | y (i : I) | w | t₁ | t₂ | b | extra (e : E)
  deriving DecidableEq, Fintype

open Vertex
variable {I E : Type*} [Fintype I] [DecidableEq I]

def useY (H : SimpleGraph I) (π : I → Bit) (i : I) : Prop :=
  (neighborCount H univ i : Bit) = π i

def adjacent (H : SimpleGraph I) (π : I → Bit) (toggle : Bool) :
    Vertex I E → Vertex I E → Prop
  | a i, a j => H.Adj i j
  | a i, x j | x j, a i => i=j
  | a i, y j | y j, a i => i=j ∧ useY H π i
  | x _, w | w, x _ | w, t₁ | t₁, w | w, t₂ | t₂, w | t₁, t₂ | t₂, t₁ => True
  | b, w | w, b => toggle=true
  | _, _ => False

def graph (H : SimpleGraph I) (π : I → Bit) (toggle : Bool) : SimpleGraph (Vertex I E) where
  Adj := adjacent H π toggle
  symm := ⟨by intro v u h; cases v <;> cases u <;> first | exact h | exact H.adj_symm h⟩
  loopless := ⟨by intro v; cases v <;> simp [adjacent]⟩

def baseEmbedding : I ↪ Vertex I E := ⟨a,fun _ _ h => Vertex.a.inj h⟩

variable [Fintype E] [DecidableEq E]

theorem degree_base (H : SimpleGraph I) (π : I → Bit) (t : Bool) (i : I) :
    (neighborCount (graph H π t : SimpleGraph (Vertex I E)) univ (a i) : Bit) = π i := by
  let S := (univ.filter (H.Adj i)).map (baseEmbedding (E:=E))
  have base (v : Vertex I E) : v∈S ↔ ∃ j, H.Adj i j ∧ a j=v := by
    simp [S,baseEmbedding]
  have freshX : x i ∉ S := by simp [base]
  have freshY : y i ∉ S := by simp [base]
  have count : S.card = neighborCount H univ i := card_map ..
  by_cases matchParity : useY H π i
  · have neigh : univ.filter ((graph H π t).Adj (a i)) = insert (x i) (insert (y i) S) := by
      ext v
      cases v <;> simp [graph,adjacent,base,matchParity,eq_comm]
    unfold neighborCount
    rw [neigh,card_insert_of_notMem (by simp [freshX]),card_insert_of_notMem freshY,count]
    push_cast
    change (neighborCount H univ i:Bit) = π i at matchParity
    rw [add_assoc,show (1:Bit)+1=0 from rfl,add_zero,matchParity]
  · have neigh : univ.filter ((graph H π t).Adj (a i)) = insert (x i) S := by
      ext v
      cases v <;> simp [graph,adjacent,base,matchParity,eq_comm]
    unfold neighborCount
    rw [neigh,card_insert_of_notMem freshX,count,Nat.cast_add,Nat.cast_one]
    change (neighborCount H univ i : Bit) ≠ π i at matchParity
    rcases bit_cases (neighborCount H univ i : Bit) with h|h <;>
      rcases bit_cases (π i) with j|j <;> simp_all
    rfl

theorem edge_flip (H : SimpleGraph I) (π : I → Bit) :
    (graph H π true : SimpleGraph (Vertex I E)).edgeFinset.card =
      (graph H π false : SimpleGraph (Vertex I E)).edgeFinset.card + 1 := by
  have edge : (graph H π true : SimpleGraph (Vertex I E)).edgeFinset =
      insert s(b,w) (graph H π false : SimpleGraph (Vertex I E)).edgeFinset := by
    ext e
    induction e using Sym2.inductionOn with
    | _ v u =>
      cases v <;> cases u <;> simp [graph,adjacent]
  rw [edge,card_insert_of_notMem]
  simp [graph,adjacent]

theorem set_edge_parity (H : SimpleGraph I) (π : I → Bit) (s : Bit) :
    ∃ t, ((graph H π t : SimpleGraph (Vertex I E)).edgeFinset.card : Bit) = s := by
  by_cases h : ((graph H π false : SimpleGraph (Vertex I E)).edgeFinset.card : Bit)=s
  · exact ⟨false,h⟩
  refine ⟨true,?_⟩
  rw [edge_flip,Nat.cast_add,Nat.cast_one]
  rcases bit_cases ((graph H π false : SimpleGraph (Vertex I E)).edgeFinset.card : Bit) with z|z <;>
    rcases bit_cases s with j|j <;> simp_all
  rfl

end
end EvenDegeneracy.Completion
