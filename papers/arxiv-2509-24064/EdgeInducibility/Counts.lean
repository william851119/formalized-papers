import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace EdgeInducibility
open Finset SimpleGraph Filter Real
open scoped Classical Topology
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W]

/-- The vertex sets of the induced copies of G in H. -/
def copySets (G : SimpleGraph V) (H : SimpleGraph W) : Finset (Finset W) :=
  univ.filter fun S => Nonempty (G ≃g H.induce (S : Set W))

omit [Fintype V] in
@[simp] theorem mem_copySets (G : SimpleGraph V) (H : SimpleGraph W) (S : Finset W) :
    S∈copySets G H ↔ Nonempty (G ≃g H.induce (S : Set W)) := by simp [copySets]

def copies (G : SimpleGraph V) (H : SimpleGraph W) := (copySets G H).card
def labelled (G : SimpleGraph V) (H : SimpleGraph W) := Fintype.card (G ↪g H)

instance finiteIso (G : SimpleGraph V) (H : SimpleGraph W) : Fintype (G ≃g H) :=
  Fintype.ofInjective (fun e : G ≃g H => (e : V → W)) (by intro e f h; ext v; exact congrFun h v)

def aut (G : SimpleGraph V) := Fintype.card (G ≃g G)

theorem aut_pos (G : SimpleGraph V) : 0<aut G :=
  Fintype.card_pos_iff.mpr ⟨RelIso.refl _⟩

/-- Section 2.1. A fractional independent set assigns adjacent vertices
a combined weight of at most one. -/
def FractionalIndependent (G : SimpleGraph V) (x : V → ℝ) : Prop :=
  (∀ v, x v∈Set.Icc (0:ℝ) 1) ∧ ∀ v w,G.Adj v w → x v+x w≤1

def fractionalNumber (G : SimpleGraph V) : ℝ :=
  sSup ((fun x : V → ℝ => ∑ v,x v) '' {x | FractionalIndependent G x})

/-- Maximum induced-copy count on n vertices. -/
def vertexExtremum (G : SimpleGraph V) (n : ℕ) : ℕ :=
  sSup {k | ∃ H : SimpleGraph (Fin n), copies G H=k}

/-- Maximum induced-copy count on m edges, over finite hosts of every size. -/
def edgeExtremum (G : SimpleGraph V) (m : ℕ) : ℕ :=
  sSup {k | ∃ n, ∃ H : SimpleGraph (Fin n), H.edgeFinset.card=m ∧ copies G H=k}

def vertexInducibility (G : SimpleGraph V) : ℝ :=
  limsup (fun n : ℕ => (vertexExtremum G n:ℝ)/(n.choose (Fintype.card V):ℝ)) atTop

/-- Definition 1.3. The pattern is assumed to have no isolated vertices
in all uses of the edge extremum and the limiting density. -/
def edgeInducibility (G : SimpleGraph V) : ℝ :=
  limsup (fun m : ℕ => (aut G:ℝ)*edgeExtremum G m/(2*(m:ℝ))^(fractionalNumber G)) atTop

end
end EdgeInducibility
