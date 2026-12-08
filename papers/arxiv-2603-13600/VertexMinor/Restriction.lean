import VertexMinor.Basic

namespace VertexMinor
open SimpleGraph
variable {V W : Type*}

/-- Vertex deletion commutes with local complementation at a retained vertex. -/
theorem comap_localCompl (G : SimpleGraph W) (e : V ↪ W) (v : V) :
    (localCompl G (e v)).comap e=localCompl (G.comap e) v := by
  ext i j
  change ((e i≠e j) ∧ _) ↔ ((i≠j) ∧ _)
  rw [e.injective.ne_iff]
  rfl

theorem comap_atVertices (G : SimpleGraph W) (e : V ↪ W) (vs : List V) :
    (atVertices G (vs.map e)).comap e=atVertices (G.comap e) vs := by
  induction vs generalizing G with
  | nil => rfl
  | cons v vs ih =>
    simpa only [List.map_cons,atVertices_cons,←comap_localCompl] using ih (localCompl G (e v))

theorem lift_sequence (G : SimpleGraph V) (S : Set V) (vs : List S) :
    ∃ pivots : List V, (atVertices G pivots).induce S=atVertices (G.induce S) vs :=
  ⟨vs.map (Function.Embedding.subtype S), comap_atVertices G (Function.Embedding.subtype S) vs⟩

end VertexMinor
