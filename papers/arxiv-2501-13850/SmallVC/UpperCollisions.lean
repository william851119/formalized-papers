import SmallVC.Sunflower
import SmallVC.LowDegree

namespace SmallVC
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [DecidableEq α]

/-- A member meeting J once has a unique vertex on J and an outside edge. -/
theorem split_one {A J : Finset α} (one : (A ∩ J).card=1) :
    ∃ j∈J, A=insert j (A\J) := by
  obtain ⟨j,same⟩ := card_eq_one.mp one
  have both : j∈A∩J := same ▸ mem_singleton_self _
  refine ⟨j,(mem_inter.mp both).2,?_⟩
  ext z
  constructor
  · intro za
    by_cases zj : z∈J
    · exact mem_insert.mpr (Or.inl (mem_singleton.mp (same ▸ mem_inter.mpr ⟨za,zj⟩)))
    · exact mem_insert_of_mem (mem_sdiff.mpr ⟨za,zj⟩)
  · intro h
    rcases mem_insert.mp h with rfl|h
    · exact (mem_inter.mp both).1
    · exact (mem_sdiff.mp h).1

theorem outside_edge_color {F : Finset (Finset α)} {J D : Finset α}
    (h : D∈outsideEdges F J) : ∃ j∈J, insert j D∈F := by
  obtain ⟨A,ha,rfl⟩ := mem_image.mp h
  obtain ⟨j,hj,eq⟩ := split_one (mem_filter.mp ha).2
  exact ⟨j,hj,eq ▸ (mem_filter.mp ha).1⟩

/-- A missing codimension-one face forces the J-vertex of every other
outside edge containing that face. -/
theorem tag_forced {F : Finset (Finset α)} {J D D' W : Finset α} {d : ℕ} {j k : α}
    (base : Missing F (insert j D) W) (wj : W⊆D) (wsize : W.card+1=d)
    (one : D.card=d) (other : D'.card=d) (apart : D≠D')
    (dj : Disjoint D J) (ej : Disjoint D' J) (jJ : j∈J) (kJ : k∈J)
    (mem : insert k D'∈F) (we : W⊆D') : k=j := by
  have notAll : ¬D⊆D' := fun h => apart (eq_of_subset_of_card_le h (by omega))
  have less : D∩D' ⊂ D := ssubset_of_subset_of_ne inter_subset_left (fun eq => notAll (inter_eq_left.mp eq))
  have cap := card_lt_card less
  have eq : W=D∩D' := eq_of_subset_of_card_le (subset_inter wj we) (by omega)
  by_contra ne
  apply base.2 (insert k D') mem
  rw [eq]
  ext x
  have nke : k∉D := fun h => disjoint_left.mp dj h kJ
  have nje : j∉D' := fun h => disjoint_left.mp ej h jJ
  simp only [mem_inter,mem_insert]
  constructor
  · rintro ⟨rfl|h,rfl|g⟩
    · contradiction
    · contradiction
    · contradiction
    · exact ⟨h,g⟩
  · exact fun h => ⟨Or.inr h.1,Or.inr h.2⟩

/-- Two members in the same nontrivial fiber, with their chosen traces. -/
structure Collision (F : Finset (Finset α)) (w : Finset α → Finset α)
    (J D : Finset α) (d : ℕ) where
  dis : Disjoint D J
  size : D.card=d
  left : α
  right : α
  left_mem : left∈J
  right_mem : right∈J
  ne : left≠right
  first : insert left D∈F
  second : insert right D∈F
  first_sub : w (insert left D) ⊆ D
  second_sub : w (insert right D) ⊆ D
  first_card : (w (insert left D)).card+1=d
  second_card : (w (insert right D)).card+1=d

theorem Collision.edge_mem {F : Finset (Finset α)} {w : Finset α → Finset α}
    {J D : Finset α} {d : ℕ} (c : Collision F w J D d) : D∈outsideEdges F J := by
  refine mem_image.mpr ⟨insert c.left D,mem_filter.mpr ⟨c.first,?_⟩,?_⟩
  · simp [insert_inter_of_mem c.left_mem,disjoint_iff_inter_eq_empty.mp c.dis]
  · ext x
    simp only [mem_sdiff,mem_insert]
    constructor
    · rintro ⟨rfl|h,no⟩
      · exact (no c.left_mem).elim
      · exact h
    · exact fun hx => ⟨Or.inr hx,disjoint_left.mp c.dis hx⟩

/-- A repeated outside edge cannot contain either chosen witness of
another repeated outside edge. -/
theorem Collision.excludes {F : Finset (Finset α)} {w : Finset α → Finset α}
    {J D E W : Finset α} {d : ℕ} (c : Collision F w J E d)
    {j : α} (miss : Missing F (insert j D) W) (sub : W⊆D) (wc : W.card+1=d)
    (sz : D.card=d) (dj : Disjoint D J) (jJ : j∈J) (ne : D≠E) :
    ¬W⊆E := by
  intro inside
  have a := tag_forced miss sub wc sz c.size ne dj c.dis jJ c.left_mem c.first inside
  have b := tag_forced miss sub wc sz c.size ne dj c.dis jJ c.right_mem c.second inside
  exact c.ne (a.trans b.symm)

/-- An equal-witness collision identifies a face with exactly one
possible neighboring outside edge. -/
theorem Collision.same_unique {F : Finset (Finset α)} {w : Finset α → Finset α}
    {J D E : Finset α} {d : ℕ} (c : Collision F w J D d)
    (wit : ∀ A∈F, Missing F A (w A)) (same : w (insert c.left D)=w (insert c.right D))
    (uniform : Uniform F (d+1))
    (edge : E∈outsideEdges F J) (sub : w (insert c.left D)⊆E) : E=D := by
  by_contra ne
  obtain ⟨A,mem,rfl⟩ := mem_image.mp edge
  obtain ⟨aF,one⟩ := mem_filter.mp mem
  obtain ⟨j,jJ,eq⟩ := split_one one
  have ins : insert j (A\J) ∈ F := eq ▸ aF
  have dj : Disjoint (A\J) J := sdiff_disjoint
  have s := card_sdiff_add_card_inter A J
  have az := uniform A aF
  have es : (A\J).card=d := by omega
  have l := tag_forced (wit _ c.first) c.first_sub c.first_card c.size es (Ne.symm ne) c.dis dj
    c.left_mem jJ ins sub
  have r := tag_forced (wit _ c.second) c.second_sub c.second_card c.size es (Ne.symm ne) c.dis dj
    c.right_mem jJ ins (same ▸ sub)
  exact c.ne (l.symm.trans r)

end
end SmallVC
