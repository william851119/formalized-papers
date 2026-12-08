import HypergraphJoints.ConeChart

namespace HypergraphJoints.Cone
open Finset Function
open scoped Classical
noncomputable section
variable {d : ℕ} {V : Type*} [Fintype V]

/-- Definition 1.5. Each edge of the base pattern contains all t new
vertices in the cone. The two summands label the original and new vertices. -/
def coneEdge (t : ℕ) (e : Finset (Fin d)) : Finset (Fin d ⊕ Fin t) := e.disjSum univ
def cone (t : ℕ) (H : Finset (Finset (Fin d))) := H.image (coneEdge t)

@[simp] theorem coneEdge_card (t : ℕ) (e : Finset (Fin d)) : (coneEdge t e).card=e.card+t := by
  simp [coneEdge]

def Contains (H : Finset (Finset (Fin d))) (t : ℕ) (G : Finset (Finset V)) (D : Finset V) : Prop :=
  ∃ σ : (Fin d ⊕ Fin t) ↪ V, univ.map σ=D ∧ ∀e∈H,(coneEdge t e).map σ∈G

/-- The supporting vertex sets are counted once even if several embeddings
on the same vertex set carry the pattern into the host. -/
def supports (H : Finset (Finset (Fin d))) (t : ℕ) (G : Finset (Finset V)) :=
  univ.filter (Contains H t G)

@[simp] theorem mem_supports {H : Finset (Finset (Fin d))} {t : ℕ} {G : Finset (Finset V)} {D : Finset V} :
    D∈supports H t G ↔ Contains H t G D := by simp [supports]

theorem support_card {H : Finset (Finset (Fin d))} {t : ℕ} {G : Finset (Finset V)} {D : Finset V}
    (p : D∈supports H t G) : D.card=d+t := by
  obtain ⟨σ,eq,_⟩:=mem_supports.mp p
  rw [←eq,card_map,card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]

theorem supports_antitone {H H' : Finset (Finset (Fin d))} (sub : H⊆H') (t : ℕ) (G : Finset (Finset V)) :
    supports H' t G⊆supports H t G := by
  intro D h
  obtain ⟨σ,eq,inc⟩:=mem_supports.mp h
  exact mem_supports.mpr ⟨σ,eq,fun e he=>inc e (sub he)⟩

theorem full_edge_bound {H : Finset (Finset (Fin d))} (full : univ∈H) (t : ℕ) (G : Finset (Finset V)) :
    (supports H t G).card≤G.card := by
  apply card_le_card
  intro D h
  obtain ⟨σ,eq,inc⟩:=mem_supports.mp h
  have all : coneEdge t (univ : Finset (Fin d))=univ := by
    ext z; cases z <;> simp [coneEdge]
  simpa only [all,eq] using inc univ full

end
end HypergraphJoints.Cone
