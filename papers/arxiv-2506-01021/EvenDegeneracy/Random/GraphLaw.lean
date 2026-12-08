import EvenDegeneracy.Random.Bits
import EvenDegeneracy.Removal
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Sym.Card

namespace EvenDegeneracy.Random
open Finset CliquePowers.Entropy SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The potential edges of a loopless graph. -/
abbrev Pair (V : Type*) := {e : Sym2 V // ¬e.IsDiag}

def decode (x : Pair V → Bit) : SimpleGraph V :=
  fromEdgeSet {e | ∃h : ¬e.IsDiag, x ⟨e,h⟩ = 1}

def encode (G : SimpleGraph V) (e : Pair V) : Bit := if e.val∈G.edgeSet then 1 else 0

omit [Fintype V] [DecidableEq V] in
theorem decode_edge (x : Pair V → Bit) (e : Pair V) : e.val∈(decode x).edgeSet ↔ x e=1 := by
  simp [decode,Sym2.mem_diagSet,e.property]

/-- Identifying an arbitrary simple graph with the indicators of its unordered pairs. -/
def edgeCoordinates (V : Type*) : (Pair V → Bit) ≃ SimpleGraph V where
  toFun := decode
  invFun := encode
  left_inv x := by
    funext e
    simp only [encode,decode_edge]
    rcases bit_cases (x e) with h|h <;> simp [h]
  right_inv G := by
    apply edgeSet_injective
    ext e
    by_cases diag : e.IsDiag
    · exact iff_of_false ((decode (encode G)).not_mem_edgeSet_of_isDiag diag) (G.not_mem_edgeSet_of_isDiag diag)
    · change ((⟨e,diag⟩ : Pair V).val∈(decode (encode G)).edgeSet) ↔ _
      rw [decode_edge (encode G) ⟨e,diag⟩]
      simp [encode]

/-- Independent Bernoulli(p) sampling on every unordered non-loop edge. -/
def graphLaw (V : Type*) [Fintype V] [DecidableEq V] (p : ℝ) (hp : 0≤p) (hq : p≤1) : Law (SimpleGraph V) :=
  push (iidBits p hp hq (Pair V)) (edgeCoordinates V)

theorem graphLaw_mass (p : ℝ) (hp : 0≤p) (hq : p≤1) (G : SimpleGraph V) :
    (graphLaw V p hp hq).mass G = ∏ e : Pair V,bitMass p (encode G e) := by
  rw [graphLaw,push_mass]
  simp only [Equiv.apply_eq_iff_eq_symm_apply,sum_ite_eq',mem_univ,if_true]
  rfl

/-- Definition 2.1 records the induced graph on the revealed part, the full degree
parities on that part and the parity of the total edge count. -/
def revealed (A : Finset V) (G : SimpleGraph V) : SimpleGraph (↥A) × (↥A → Bit) × Bit :=
  (G.induce (A : Set V),fun a=>(neighborCount G univ a.val : Bit),(G.edgeFinset.card : Bit))

def partiallyRevealed (p : ℝ) (hp : 0≤p) (hq : p≤1) (A : Finset V) (info : SimpleGraph (↥A) × (↥A → Bit) × Bit)
    (positive : 0<prob (graphLaw V p hp hq) (fun G=>revealed A G=info)) : Law (SimpleGraph V) :=
  condition (graphLaw V p hp hq) (fun G=>revealed A G=info) positive

end
end EvenDegeneracy.Random
