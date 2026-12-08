import VertexMinor.FairFinite
import VertexMinor.MixingMatrix

namespace VertexMinor
open SimpleGraph Finset Kernel Blocks EvenDegeneracy.Random CliquePowers.Entropy Fair
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

private def includeSet {S T : Finset V} (h : S⊆T) : S ↪ T :=
  ⟨fun i=>⟨i.val,h i.prop⟩,fun _ _ eq=>Subtype.ext (congrArg (fun i:T=>i.val) eq)⟩

/-- Extend a prescribed vertex set to a block of size s and label both sides.
The inclusion of the original target factors through the first block. -/
theorem target_partition (S : Finset V) {s : ℕ} (small : S.card≤s) (room : s≤Fintype.card V) :
    ∃ e : Fin s ⊕ Fin (Fintype.card V-s) ≃ V, ∃ w : S ↪ Fin s,
      w.trans (left e)=Function.Embedding.subtype (·∈S) := by
  obtain ⟨T,sub,_,size⟩ := exists_subsuperset_card_eq (subset_univ S) small (by simpa using room)
  let a : T ≃ Fin s := Fintype.equivFinOfCardEq (by simpa using size)
  let b : {i:V // i∉T} ≃ Fin (Fintype.card V-s) := Fintype.equivFinOfCardEq (by
    have h := Fintype.card_congr (Equiv.sumCompl (·∈T))
    simp only [Fintype.card_sum,Fintype.card_coe,size] at h
    omega)
  let e := (Equiv.sumCongr a.symm b.symm).trans (Equiv.sumCompl (·∈T))
  let w := (includeSet sub).trans a.toEmbedding
  refine ⟨e,w,?_⟩
  ext j
  change ↑(a.symm (a (includeSet sub j)))=j.val
  rw [a.symm_apply_apply]
  rfl

/-- Restricting a labelled target preserves realizability. -/
theorem Realizes.restrict {T U X : Type*} {G : SimpleGraph X} {u : U ↪ X}
    (h : Realizes G u) (t : T ↪ U) : Realizes G (t.trans u) := by
  intro H
  obtain ⟨p,hp⟩ := h (H.map t)
  refine ⟨p,?_⟩
  change ((atVertices G p).comap u).comap t=_
  rw [hp,comap_map_eq]

theorem universal_down_closed (G : SimpleGraph V) {j k : ℕ} (h : Universal G k)
    (less : j≤k) (room : k≤Fintype.card V) : Universal G j := by
  intro S hj
  obtain ⟨T,sub,_,size⟩ := exists_subsuperset_card_eq (subset_univ S) (hj ▸ less) (by simpa using room)
  have hr : Realizes G (Function.Embedding.subtype (·∈T)) := h T size
  exact Realizes.restrict hr (includeSet sub)

omit [Fintype V] in
/-- All labelled targets inside the large block lift back through the pivot sequence. -/
theorem realize_after_block (G : SimpleGraph V) {s r k : ℕ} (e : Fin s⊕Fin r≃V)
    (S : Finset V) (w : S ↪ Fin s) (inc : w.trans (left e)=Function.Embedding.subtype (·∈S))
    (size : S.card=k) (h : Universal ((atVertices G (pivotList (right e))).comap (left e)) k) :
    Realizes G (Function.Embedding.subtype (·∈S)) := by
  have minor := realizes_embedding h w (by simpa using size)
  have lift := realizes_from_region (left e) w minor
  rw [inc] at lift
  intro H
  obtain ⟨vs,hvs⟩ := lift H
  exact ⟨pivotList (right e)++vs,by rwa [atVertices_append]⟩

/-- Finite transfer in Theorem 1.3. Distribution error, fair-graph failure and the
union over labelled target sets are accounted for separately. -/
theorem dense_transfer [DecidableEq V] (P : Law (SimpleGraph V)) {s k : ℕ}
    (small : k≤s) (room : s≤Fintype.card V) (δ ε : ℝ)
    (fair : prob (graphLaw (Fin s) (1/2) (by norm_num) (by norm_num))
      (fun G=>¬Universal G k) ≤ ε)
    (mix : ∀e : Fin s⊕Fin (Fintype.card V-s)≃V, ∀E : SimpleGraph (Fin s)→Prop,
      prob P (fun G=> E ((atVertices G (pivotList (right e))).comap (left e)))
        ≤ prob (graphLaw (Fin s) (1/2) (by norm_num) (by norm_num)) E+δ) :
    prob P (fun G=>¬Universal G k) ≤ ((Fintype.card V).choose k:ℝ)*(ε+δ) := by
  apply target_union
  intro S size
  obtain ⟨e,w,inc⟩ := target_partition S (size ▸ small) room
  have useMix := mix e (fun G=>¬Universal G k)
  apply (prob_mono _ _ _ (fun G h good=>h (realize_after_block G e S w inc size good))).trans
    (useMix.trans (add_le_add fair le_rfl))

end
end VertexMinor
