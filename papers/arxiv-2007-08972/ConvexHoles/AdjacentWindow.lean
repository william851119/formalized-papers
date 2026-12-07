import ConvexHoles.DoubleSectorSample
import ConvexHoles.DoubleWindowCertificate
import ConvexHoles.CriticalFanOrder
import ConvexHoles.SignatureWedges

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

private theorem wedge_split {c u m v : Space 2} (one : 0<planarOrientation c u m)
    (two : 0<planarOrientation c m v) (whole : 0<planarOrientation c u v) :
    planarWedge c u v=planarWedge c u m ∪ planarWedge c m v := by
  have mid := (mem_wedge_iff_sides whole).mpr ⟨one.le,two.le⟩
  apply Set.Subset.antisymm _ (Set.union_subset
    (planarWedge_subset_of_endpoints (wedge_vertices ..).2.1 mid)
    (planarWedge_subset_of_endpoints mid (wedge_vertices ..).2.2))
  intro x hx
  obtain ⟨l,r⟩ := (mem_wedge_iff_sides whole).mp hx
  by_cases left : 0≤planarOrientation c x m
  · exact Or.inl ((mem_wedge_iff_sides one).mpr ⟨l,left⟩)
  · exact Or.inr ((mem_wedge_iff_sides two).mpr ⟨by rw [orientation_swap c x m]; linarith,r⟩)

/-- Two consecutive primitive wedges in a convex angular interval, each
containing exactly two right points, force a mixed five-hole if there
is at least one more right point. -/
theorem convex_adjacent_doubles {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (xinj : Set.InjOn (fun p : Space 2=>p 0) (A∪B : Finset _))
    (sep : ∀a∈A,∀b∈B,a 0<b 0) (many : 5≤B.card) {c u m v : Space 2}
    (ca : c∈A) (ua : u∈A) (ma : m∈A) (va : v∈A)
    (one : 0<planarOrientation c u m) (two : 0<planarOrientation c m v)
    (whole : 0<planarOrientation c u v)
    (clean₁ : ∀a∈A,a∈planarWedge c u m → a=c ∨ a=u ∨ a=m)
    (clean₂ : ∀a∈A,a∈planarWedge c m v → a=c ∨ a=m ∨ a=v)
    (two₁ : (B.filter (·∈planarWedge c u m)).card=2)
    (two₂ : (B.filter (·∈planarWedge c m v)).card=2) : (dividedHoles A B).Nonempty := by
  have uv : u≠v := by rintro rfl; simp at whole
  obtain ⟨S⟩ := two_sector_sample gp xinj sep many ca ua ma va one two uv clean₁ clean₂ two₁ two₂
  have split := wedge_split one two whole
  apply divided_hole_of_window_refutation gp (convex_planarWedge c u v) S.points S.onto _
    S.sub _ S.left S.right S.sep _ _ DoubleWindowCertificate.Proof.refute
  · intro x xp xw
    exact S.known x xp (split ▸ xw)
  · intro i hi
    exact split ▸ S.inside i hi
  · intro t ht
    change t∈(([(0,1,2),(0,2,3),(0,1,3)] : List (ℕ×ℕ×ℕ))++firstTwoTurns) at ht
    obtain head|tail := List.mem_append.mp ht
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at head
      rcases head with eq|eq|eq <;> subst t <;>
        simp only [S.apex,S.first,S.middle,S.last,tripleSign,decide_eq_true_eq]
      exacts [one,two,whole]
    · exact S.shape t tail
  · intro positive
    apply S.outside
    rw [←split]
    rw [S.apex,S.first,S.last] at positive
    simp only [tripleSign,decide_eq_true_eq] at positive
    exact (mem_wedge_iff_sides whole).mpr ⟨positive.1.le,positive.2.le⟩

end
end ConvexHoles
