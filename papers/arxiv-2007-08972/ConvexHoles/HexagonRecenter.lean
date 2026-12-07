import ConvexHoles.HexagonMatching

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical Fin.NatCast
noncomputable section

theorem successor_add {n : ℕ} [NeZero n] (hn : 2≤n) (i : Fin n) : successor i=i+1 := by
  apply Fin.ext
  rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<n)]
  by_cases h : i.val+1<n
  · simp [successor,h,Nat.mod_eq_of_lt h]
  · have eq : i.val+1=n := by omega
    simp [successor,h,eq]

namespace LayeredFan
variable {b c : ℕ} [NeZero b] [NeZero c] {V U : Finset Pt} {B : Fin b ↪ Pt} {C : Fin c ↪ Pt} {d : Pt}
variable (h : LayeredFan V U B C d)
include h

/-- In the all-occupied equality case, consecutive fan apexes are the
two consecutive endpoints of the inner edge met by their shared radial
line. In particular their cyclic order agrees with the hull order. -/
theorem edge_matching (occ : ∀i,(fanApex V U B d i).isSome=true) (small : (layer (core U)).card≤b) (i : Fin b) :
    ∃j : Fin c, C j=apexAt V U B d i ∧ C (successor j)=apexAt V U B d (successor i) := by
  let k := successor i
  let f := apexAt V U B d
  have spec (a) : IsFanApex V U B d a (f a) := fanApex_spec (apexAt_some (occ a))
  obtain ⟨j,ray⟩ := fan_ray h.gp h.inner_mem h.center_mem (h.outer_mem k) (h.center_ne_outer k) h.center_ne_inner
    (h.outer_ne_inner k) (h.inner_hull_eq ▸ subset_convexHull ℝ _ (mem_sdiff.mp h.dc).1)
  have left := h.left_endpoint i j (spec i) ray
  have right := h.right_endpoint k j (spec k) ray
  have unique := (h.exact_matching occ small).2.2
  have ext (a) {z} (last : z=B a ∨ z=B (successor a)) :
      convexHull ℝ ({d,f a,z}:Set Pt) ⊆ fanTriangle B d a := by
    apply convexHull_min _ (convex_convexHull ℝ _)
    rintro x (rfl|rfl|eq)
    · exact subset_convexHull ℝ _ (by simp)
    · exact (spec a).2.1
    · rw [Set.mem_singleton_iff.mp eq]
      rcases last with rfl|rfl <;> exact subset_convexHull ℝ _ (by simp)
  exact ⟨j,unique i _ (h.inner j) (ext i (Or.inr rfl) left),unique k _ (h.inner _) (ext k (Or.inl rfl) right)⟩

/-- Moving the center to another point in the fourth layer preserves the
entire cyclic matching between middle edges and third-layer apexes. -/
theorem recenter {d' : Pt} (h' : LayeredFan V U B C d')
    (occ : ∀i,(fanApex V U B d i).isSome=true) (occ' : ∀i,(fanApex V U B d' i).isSome=true)
    (small : (layer (core U)).card≤b) : apexAt V U B d=apexAt V U B d' := by
  by_cases same : d'=d
  · rw [same]
  let f := apexAt V U B d
  let g := apexAt V U B d'
  have spec (i) : IsFanApex V U B d i (f i) := fanApex_spec (apexAt_some (occ i))
  have uniq := (h'.exact_matching occ' small).2.2
  obtain ⟨i,di⟩ := fan_triangle (le_trans (by decide : 2≤3) h.bs) h.bt h.gp h.outer_mem
    h'.center_mem h.center_mem same h'.center_ne_outer h.center_ne_outer
    (h.outer_hull_eq ▸ subset_convexHull ℝ _ (mem_sdiff.mp h'.center_core).1)
    (h.outer_hull_eq ▸ subset_convexHull ℝ _ (mem_sdiff.mp h.center_core).1)
  have contained : fanTriangle B d i ⊆ fanTriangle B d' i := by
    apply convexHull_min _ (convex_convexHull ℝ _)
    rintro x (rfl|rfl|eq)
    · exact di
    · exact subset_convexHull ℝ _ (by simp)
    · rw [Set.mem_singleton_iff.mp eq]
      exact subset_convexHull ℝ _ (by simp)
  have anchor : f i=g i := uniq i _ (spec i).1 (contained (spec i).2.1)
  have advance (t : Fin b) (equal : f t=g t) : f (t+1)=g (t+1) := by
    obtain ⟨j,l,r⟩ := h.edge_matching occ small t
    obtain ⟨j',l',r'⟩ := h'.edge_matching occ' small t
    obtain rfl : j=j' := C.injective (l.trans (equal.trans l'.symm))
    rw [←successor_add (le_trans (by decide : 2≤3) h.bs)]
    exact r.symm.trans r'
  have steps (s : ℕ) : f (i+(s:Fin b))=g (i+(s:Fin b)) := by
    induction s with
    | zero => simpa using anchor
    | succ s ih => simpa [Nat.cast_add,add_assoc] using advance _ ih
  funext j
  simpa [f,g] using steps (j-i).val

end LayeredFan
end
end ConvexHoles.Hexagon
