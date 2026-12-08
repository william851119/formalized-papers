import VertexMinor.BipartitePivot

namespace VertexMinor.Bipartite
open SimpleGraph Matrix EvenDegeneracy.Random Kernel
open scoped Classical
noncomputable section
variable {V T : Type*}

/-- An ordered bipartition records which one of its two classes is the left class. -/
@[ext] structure Ordered (V : Type*) where
  graph : SimpleGraph V
  left : Set V
  cross : ∀ {x y}, graph.Adj x y → (x∈left ↔ y∉left)

private def matrixAdj (A : Matrix V T Bit) : V⊕T → V⊕T → Prop
  | .inl u,.inr v => A u v=1
  | .inr v,.inl u => A u v=1
  | _,_ => False

def ofMatrix (A : Matrix V T Bit) : Ordered (V⊕T) where
  graph := ⟨matrixAdj A,⟨by rintro (u|v) (w|z) h <;> exact h⟩,⟨by rintro (u|v) <;> exact id⟩⟩
  left := Set.range Sum.inl
  cross := by rintro (u|v) (w|z) h <;> first | contradiction | simp

theorem ofMatrix_adj (A : Matrix V T Bit) (u : V) (v : T) :
    (ofMatrix A).graph.Adj (.inl u) (.inr v) ↔ A u v=1 := Iff.rfl

namespace Ordered
def exchanged (G : Ordered V) (u v : V) : Set V :=
  {x | if x=u ∨ x=v then x∉G.left else x∈G.left}

theorem exchanged_outside (G : Ordered V) {u v x : V} (xu : x≠u) (xv : x≠v) :
    x∈G.exchanged u v ↔ x∈G.left := by simp [exchanged,xu,xv]
@[simp] theorem exchanged_first (G : Ordered V) (u v : V) :
    u∈G.exchanged u v ↔ u∉G.left := by simp [exchanged]
@[simp] theorem exchanged_second (G : Ordered V) (u v : V) :
    v∈G.exchanged u v ↔ v∉G.left := by simp [exchanged]

private theorem no_edge (G : Ordered V) {x y : V} (same : x∈G.left ↔ y∈G.left) :
    of_adj G.graph x y=0 := by
  have no : ¬G.graph.Adj x y := fun h=>by have := G.cross h; tauto
  simp [of_adj,no]

private theorem off_cross (G : Ordered V) {u v x y : V} (e : G.graph.Adj u v)
    (xu : x≠u) (xv : x≠v) (yu : y≠u) (yv : y≠v)
    (edge : (Bipartite.pivot G.graph u v).Adj x y) : x∈G.left ↔ y∉G.left := by
  have eq := pivot_outside e xu xv yu yv edge.ne
  rw [show of_adj _ x y=1 from if_pos edge] at eq
  have diff := G.cross e
  have no := @no_edge V G
  by_contra! bad
  have same : x∈G.left ↔ y∈G.left := by tauto
  rw [no same] at eq
  by_cases x0 : x∈G.left <;> by_cases u0 : u∈G.left
  all_goals first
    | rw [no (show x∈G.left ↔ u∈G.left by tauto),no (show y∈G.left ↔ u∈G.left by tauto)] at eq; simp at eq
    | rw [no (show x∈G.left ↔ v∈G.left by tauto),no (show y∈G.left ↔ v∈G.left by tauto)] at eq; simp at eq

/-- The pivot swaps the two incident vertices between color classes. -/
def pivot (G : Ordered V) (u v : V) (edge : G.graph.Adj u v) : Ordered V where
  graph := Bipartite.pivot G.graph u v
  left := G.exchanged u v
  cross {x y} h := by
    have uv := G.cross edge
    by_cases xu : x=u <;> by_cases xv : x=v <;> by_cases yu : y=u <;> by_cases yv : y=v
    all_goals try subst x
    all_goals try subst y
    all_goals try exact False.elim (h.ne rfl)
    all_goals try exact False.elim (edge.ne (by assumption))
    all_goals try simp only [exchanged_first,exchanged_second,not_not]
    all_goals first
      | tauto
      | rw [exchanged_outside _ yu yv]; have := G.cross ((pivot_left edge yu yv).mp h); tauto
      | rw [exchanged_outside _ yu yv]; have := G.cross ((pivot_right edge yu yv).mp h); tauto
      | rw [exchanged_outside _ xu xv]; have := G.cross ((pivot_left edge xu xv).mp h.symm); tauto
      | rw [exchanged_outside _ xu xv]; have := G.cross ((pivot_right edge xu xv).mp h.symm); tauto
      | rw [exchanged_outside _ xu xv,exchanged_outside _ yu yv]; exact off_cross _ edge xu xv yu yv h

inductive Pivots (G : Ordered V) : Ordered V → Prop
  | refl : Pivots G G
  | step {H : Ordered V} (prior : Pivots G H) (u v : V) (edge : H.graph.Adj u v) : Pivots G (H.pivot u v edge)

theorem Pivots.single (G : Ordered V) (u v : V) (edge : G.graph.Adj u v) : G.Pivots (G.pivot u v edge) :=
  Pivots.step (.refl) u v edge

theorem Pivots.trans {G H J : Ordered V} (a : G.Pivots H) (b : H.Pivots J) : G.Pivots J := by
  induction b with
  | refl => exact a
  | step _ u v e ih => exact ih.step u v e

def restrict (G : Ordered V) (f : T ↪ V) : Ordered T where
  graph := G.graph.comap f
  left := f ⁻¹' G.left
  cross h := G.cross h

def MinorOn (G : Ordered V) (f : T ↪ V) (H : Ordered T) : Prop :=
  ∃ G', G.Pivots G' ∧ G'.restrict f=H

theorem restrict_pivot (G : Ordered V) (f : T ↪ V) (u v : T) (edge : G.graph.Adj (f u) (f v)) :
    (G.pivot (f u) (f v) edge).restrict f=(G.restrict f).pivot u v edge := by
  apply Ordered.ext
  · change (atVertices G.graph ([f u,f v,f u])).comap f=atVertices (G.graph.comap f) [u,v,u]
    exact comap_atVertices G.graph f [u,v,u]
  · ext x
    simp [restrict,pivot,exchanged,f.injective.eq_iff]

theorem Pivots.lift (G : Ordered V) (f : T ↪ V) {H : Ordered T}
    (h : (G.restrict f).Pivots H) : G.MinorOn f H := by
  induction h with
  | refl => exact ⟨G,.refl,rfl⟩
  | step _ u v edge ih =>
    obtain ⟨G',prior,eq⟩ := ih
    subst_vars
    exact ⟨_,prior.step (f u) (f v) edge,restrict_pivot G' f u v edge⟩

end Ordered
end
end VertexMinor.Bipartite
