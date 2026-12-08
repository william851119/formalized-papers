import EntropyTuran.SpectralLaw
import EntropyTuran.Tents.Gluing
import KKEntropy.Preliminaries

namespace ColorfulKK
open CliquePowers CliquePowers.Entropy Finset
open scoped Classical
noncomputable section

/-- An edge has at most one color. The value none denotes a missing edge. -/
structure Graph (V : Type*) (r : ℕ) where
  color : V→V→Option (Fin r)
  symm : ∀u v,color u v=color v u
  loopless : ∀v,color v v=none

namespace Graph
variable {V : Type*} {r d : ℕ} (G : Graph V r)

def Proper (S : Finset V) : Prop :=
  (∀u∈S,∀v∈S,u≠v → (G.color u v).isSome=true) ∧
  ∀u∈S,∀v∈S,∀w∈S,u≠v → u≠w → v≠w → G.color u v≠G.color u w

variable [Fintype V]

def cliques (d : ℕ) : Finset (Finset V) :=
  ((univ : Finset V).powersetCard d).filter G.Proper

theorem mem_cliques {S : Finset V} : S∈G.cliques d ↔ S.card=d ∧ G.Proper S := by
  simp [cliques,mem_powersetCard]

theorem cliques_uniform (d : ℕ) : Uniform (G.cliques d) d :=
  fun _ h=>(G.mem_cliques.mp h).1

abbrev Sample (d : ℕ) := Ordered (G.cliques d) d

def vertex (i : Fin d) (x : G.Sample d) := Ordered.tuple x i

theorem vertices_ne (x : G.Sample d) {i j : Fin d} (ne : i≠j) : G.vertex i x≠G.vertex j x :=
  (Ordered.tuple_injective x).ne ne

theorem colored (x : G.Sample d) {i j : Fin d} (ne : i≠j) :
    (G.color (G.vertex i x) (G.vertex j x)).isSome=true :=
  (G.mem_cliques.mp x.1.prop).2.1 _ (x.2 i).prop _ (x.2 j).prop (G.vertices_ne x ne)

theorem proper_at (x : G.Sample d) {i j k : Fin d} (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    G.color (G.vertex i x) (G.vertex j x)≠G.color (G.vertex i x) (G.vertex k x) :=
  (G.mem_cliques.mp x.1.prop).2.2 _ (x.2 i).prop _ (x.2 j).prop _ (x.2 k).prop
    (G.vertices_ne x ij) (G.vertices_ne x ik) (G.vertices_ne x jk)

variable [DecidableEq V]

abbrev Symmetric (P : Law (G.Sample d)) := EntropyTuran.Spectral.Symmetric P

theorem uniform_symmetric (ne : Nonempty (G.Sample d)) :
    G.Symmetric (Ordered.law ne) := Ordered.law_reindex ne

theorem uniform_entropy (ne : Nonempty (G.Sample d)) :
    nats (Ordered.law ne)=Real.log ((d.factorial:ℝ)*(G.cliques d).card) := by
  rw [Ordered.nats_law,Ordered.card (G.cliques_uniform d),Nat.cast_mul]

end Graph
end
end ColorfulKK
