import HypergraphJoints.ConeChart
import HypergraphJoints.Multiplicity
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

namespace HypergraphJoints.Sharp
open Finset Polynomial TightJoints.SetTheory.Projected
open scoped Classical Polynomial
noncomputable section
variable {V K : Type*} [Fintype V] [DecidableEq V] [Field K] {d r : ℕ} {e : V ↪ K}

abbrev Layer (V : Type*) [Fintype V] (k : ℕ) := ↥((univ : Finset V).powersetCard k)

omit [DecidableEq V] in
theorem layer_size {k : ℕ} (s : Layer V k) : s.val.card = k := (mem_powersetCard.mp s.property).2
omit [DecidableEq V] in
theorem layer_card (k : ℕ) : Fintype.card (Layer V k) = (Fintype.card V).choose k := by
  simp [Layer]

theorem point_incident_iff (N : Nodes e d) (hd : 0 < d) (D : Layer V d) (E : Finset V)
    (small : E.card ≤ d) : Cone.point N D.val ∈ vertexFlat (r := d) N E ↔ E ⊆ D.val := by
  refine ⟨?_, point_mem_flat N (layer_size D)⟩
  intro belongs
  obtain ⟨q,qm,deg,eq⟩ := (mem_flat_iff N E _).mp belongs
  let A := vertex e D.val
  let B := vertex e E * q
  have hA : A.IsMonicOfDegree d := ⟨by simp [A,layer_size D], monic_vertex _ _⟩
  have hB : B.IsMonicOfDegree d := ⟨by simp [B,natDegree_mul (monic_vertex e E).ne_zero qm.ne_zero,
    deg, Nat.add_sub_of_le small], (monic_vertex _ _).mul qm⟩
  have bound := hA.natDegree_sub_lt hd.ne' hB
  have zero : A-B=0 := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ N.node.injective
    · intro i
      change (A-B).eval (N.node i) = _
      rw [eval_sub,eval_zero,sub_eq_zero]
      exact (eq i).trans (eval_mul ..).symm
    · simp [bound]
  have pol := sub_eq_zero.mp zero
  intro x hx
  apply (zero_vertex e D.val x).mp
  change A.eval (e x)=0
  rw [pol]
  simp [B,(zero_vertex e E x).mpr hx]

variable (H : Pattern d r)
abbrev FlatLabel (V : Type*) [Fintype V] (i : Fin r) := Layer V (d-H.dim i)

def localEmbedding {k : ℕ} (D : Layer V k) (u : Fin k ≃ ↥D.val) : Fin k ↪ V :=
  u.toEmbedding.trans (Function.Embedding.subtype _)

def labels (D : Layer V d) (u : Fin d ≃ ↥D.val) : H.Tuple (FlatLabel H V) :=
  fun a => ⟨(H.vertices a).map (localEmbedding D u), mem_powersetCard.mpr
    ⟨subset_univ _, by
      rw [card_map]
      have hu := H.uniform a.1 a.2.val a.2.property
      change a.2.val.card = _
      omega⟩⟩

theorem forms (N : Nodes e d) (hd : 0 < d) (D : Layer V d) (u : Fin d ≃ ↥D.val) :
    H.Forms (FlatLabel H V) (fun _ l => vertexFlat (r := d) N l.val)
      (Cone.point N D.val) (labels H D u) := by
  let v := localEmbedding D u
  have inside (i : Fin d) : v i ∈ D.val := (u i).property
  refine ⟨Cone.chart N D.val v inside,Cone.chart_zero ..,?_⟩
  intro a
  have sub : (H.vertices a).map v ⊆ D.val := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact inside i
  have missing : ∀ i, i ∉ H.vertices a → v i ∉ (H.vertices a).map v := by
    intro i hn hm
    obtain ⟨j,hj,equal⟩ := mem_map.mp hm
    exact hn (v.injective equal ▸ hj)
  have result := Cone.chart_flat N hd D.val v inside (H.vertices a) _ sub missing
    (by simp [layer_size D])
  change vertexFlat (r := d) N ((H.vertices a).map v) = _
  simpa only [layer_size D] using result

/-- The d-fold intersections of m generic hyperplanes, with all codimension
d-k intersections supplied as k-flats. Every local ordering gives a witness. -/
def arrangement (N : Nodes e d) (hd : 0 < d) : Pattern.Configuration K H (Layer V d) (FlatLabel H V) where
  point D := Cone.point N D.val
  point_injective := (Cone.point_injective N hd).comp Subtype.val_injective
  flat _ l := vertexFlat (r := d) N l.val
  flat_nonempty _ _ := AffineSubspace.mk'_nonempty ..
  flat_dimension i l := by
    rw [flat_dimension N l.val hd (Nat.sub_le _ _),layer_size l]
    have := H.dim_lt i
    omega
  joint D := by
    let u : Fin d ≃ ↥D.val := Fintype.equivOfCardEq (by simp [layer_size D])
    exact ⟨labels H D u, forms H N hd D u⟩

end
end HypergraphJoints.Sharp
