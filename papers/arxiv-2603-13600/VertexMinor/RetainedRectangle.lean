import VertexMinor.PivotTransfer
import VertexMinor.BipartiteRestriction

namespace VertexMinor.Bipartite
set_option backward.isDefEq.respectTransparency false
open EvenDegeneracy.Random Matrix Kernel
open scoped Classical
noncomputable section
variable {U V I J : Type*}

theorem Legal.lift_submatrix {A : Matrix I J Bit} (u : U→I) (v : V→J) {L}
    (valid : Legal (A.submatrix u v) L) : Legal A (L.map (Prod.map u v)) := by
  generalize eq : A.submatrix u v=B at valid
  induction valid generalizing A with
  | nil => exact .nil _
  | @cons B i j L one more ih =>
    subst B
    exact .cons one (ih (A:=schur A (u i) (v j)) rfl)

private theorem bit_entry (G : SimpleGraph U) (a b : U) : of_adj G a b=1 ↔ G.Adj a b := by
  simp [of_adj]

private theorem tracks_start (A : Matrix I J Bit) :
    Tracks (ofMatrix A) Function.Embedding.inl Function.Embedding.inr A Set.univ Set.univ := by
  constructor
  · intro x _; exact ⟨x,rfl⟩
  · intro y _; simp [ofMatrix]
  · intro x _ y _
    rcases bit_cases (A x y) with e|e <;> simp [of_adj,ofMatrix_adj,e]

private theorem tracks_retain {G : Ordered (I⊕J)} {A : Matrix I J Bit} {L R}
    (tr : Tracks G Function.Embedding.inl Function.Embedding.inr A L R)
    (u : U ↪ I) (v : V ↪ J) (hu : ∀i,u i∈L) (hv : ∀j,v j∈R) :
    G.restrict (joinSides u v)=ofMatrix (A.submatrix u v) := by
  apply Ordered.ext
  · ext a b
    rcases a with a|a <;> rcases b with b|b
    · change G.graph.Adj (.inl (u a)) (.inl (u b)) ↔ False
      exact iff_false_intro (fun h=>(G.cross h).mp (tr.left _ (hu a)) (tr.left _ (hu b)))
    · change G.graph.Adj (.inl (u a)) (.inr (v b)) ↔ A (u a) (v b)=1
      rw [←tr.entry _ (hu a) _ (hv b)]; exact (bit_entry ..).symm
    · change G.graph.Adj (.inr (v a)) (.inl (u b)) ↔ A (u b) (v a)=1
      rw [G.graph.adj_comm,←tr.entry _ (hu b) _ (hv a)]; exact (bit_entry ..).symm
    · change G.graph.Adj (.inr (v a)) (.inr (v b)) ↔ False
      exact iff_false_intro (fun h=>tr.right _ (hv a) ((G.cross h).mpr (tr.right _ (hv b))))
  · ext x
    rcases x with x|x
    · exact iff_of_true (tr.left _ (hu x)) ⟨x,rfl⟩
    · exact iff_of_false (tr.right _ (hv x)) (by simp [ofMatrix])

/-- The retained rectangle is the restriction of an actual ordered pivot minor. -/
theorem retained_minor {n t : ℕ} (A : Matrix (U⊕Fin n) (V⊕Fin n) Bit)
    (u v : Fin t→Fin n) (ok : Legal (A.submatrix Sum.inr Sum.inr) (List.ofFn (fun i=>(u i,v i)))) :
    (ofMatrix A).MinorOn (joinSides Function.Embedding.inl Function.Embedding.inl)
      (ofMatrix (fun x y=>A (.inl x) (.inl y) + (fun j=>A (.inl x) (.inr (v j))) ⬝ᵥ
        (kernel ((A.submatrix Sum.inr Sum.inr).submatrix u v) *ᵥ fun j=>A (.inr (u j)) (.inl y)))) := by
  let L := List.ofFn fun i=>((Sum.inr (u i) : U⊕Fin n),(Sum.inr (v i) : V⊕Fin n))
  have legal : Legal A L := by simpa [L,List.map_ofFn,Function.comp_def] using ok.lift_submatrix Sum.inr Sum.inr
  obtain ⟨G,piv,tr⟩ := legal.realize (tracks_start A) (by simp)
  refine ⟨G,piv,?_⟩
  rw [tracks_retain tr .inl .inl (by intro x; simp [Function.Embedding.inl,L,List.map_ofFn])
    (by intro y; simp [Function.Embedding.inl,L,List.map_ofFn])]
  apply congrArg ofMatrix
  funext x y
  exact after_dot A (fun j=>Sum.inr (u j)) (fun j=>Sum.inr (v j)) (.inl x) (.inl y)

theorem pivot_embeddings {n t : ℕ} (B : Sq n) (room : t≤B.rank) :
    ∃u v : Fin t ↪ Fin n, Legal B (List.ofFn (fun i=>(u i,v i))) := by
  obtain ⟨L,h,rfl⟩ := pivots_of_le_rank t B room
  let u (i : Fin L.length) := (L.get i).1
  let v (i : Fin L.length) := (L.get i).2
  have unique (f : Fin n×Fin n→Fin n) (nd : (L.map f).Nodup) : Function.Injective (fun i : Fin L.length=>f (L.get i)) := by
    intro a b eq
    have i : (L.map f).get ⟨a,by simp⟩ = (L.map f).get ⟨b,by simp⟩ := by simpa using eq
    exact Fin.ext (congrArg (fun k : Fin (L.map f).length=>k.val) (nd.get_inj_iff.mp i))
  refine ⟨⟨u,unique _ h.disjoint.1⟩,⟨v,unique _ h.disjoint.2⟩,?_⟩
  simpa [u,v] using h
end
end VertexMinor.Bipartite
