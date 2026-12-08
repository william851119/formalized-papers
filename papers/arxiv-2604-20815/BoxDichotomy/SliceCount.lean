import BoxDichotomy.Slices

namespace BoxDichotomy
open Finset
open scoped Classical
noncomputable section
variable {P D : Type*} {V : P→Type*} [Fintype D] [Fintype P] [∀i,Fintype (V i)]

omit [Fintype D] in
theorem card_edges (B : Family D V) : Fintype.card {v // Edge B v}=edgeCount B := by
  simp only [edgeCount,Fintype.card_subtype]

theorem slice_covers (B : Family D V) {F : P→Finset D} (dir : HasDirections B F)
    {a : P} {c : D} (absent : c∉F a) :
    edgeCount B≤∑ s : levels B c a,edgeCount (slice B c s.val) := by
  classical
  let S := levels B c a
  let image (v : {v // Edge B v}) : ↥S :=
    ⟨(B a (v.val a)).lo c,mem_image.mpr ⟨v.val a,mem_univ _,rfl⟩⟩
  have atLevel (v : {v // Edge B v}) (i : P) : InSlice B c (image v).val i (v.val i) := by
    obtain ⟨x,witness⟩ := v.property
    have eq : x c=(B a (v.val a)).lo c :=
      le_antisymm ((witness a c).2.trans_eq (fixed_coord B dir absent (v.val a))) (witness a c).1
    exact ⟨(witness i c).1.trans_eq eq,eq.symm.trans_le (witness i c).2⟩
  let f (v : {v // Edge B v}) : (s : ↥S) × {u // Edge (slice B c s.val) u} :=
    ⟨image v,⟨fun i=>⟨v.val i,atLevel v i⟩,(slice_edge B c (image v).val _).mpr v.property⟩⟩
  let forget (z : (s : ↥S) × {u // Edge (slice B c s.val) u}) : ∀i,V i := fun i=>(z.2.val i).val
  have inj : Function.Injective f := fun v w eq=>Subtype.ext (congrArg forget eq)
  have h := Fintype.card_le_of_injective f inj
  simpa only [Fintype.card_sigma,card_edges] using h

/-- Case 1 of Theorem 3.1. Apply the lower-dimensional bound in each slice
and sum the sizes. Two families have a fixed coordinate on every box. -/
theorem slice_transfer (B : Family D V) {F : P→Finset D} (dir : HasDirections B F)
    {a b : P} {c : D} (ab : a≠b) (ha : c∉F a) (hb : c∉F b) (t M : ℕ)
    (bound : ∀ s : levels B c a,edgeCount (slice B c s.val)≤M*g t (fun i=>Fintype.card (SliceLabels B c s.val i))) :
    edgeCount B≤M*g t (fun i=>Fintype.card (V i)) := by
  apply (slice_covers B dir ha).trans
  apply (sum_le_sum (fun s _=>bound s)).trans
  rw [←mul_sum]
  apply Nat.mul_le_mul_left
  exact slice_size t _ _ ab (fun s i=>slice_card_le B c s.val i)
    (sum_fixed_card B c _ a (fixed_coord B dir ha)) (sum_fixed_card B c _ b (fixed_coord B dir hb))

end
end BoxDichotomy
