import ConvexHoles.CriticalOuter
import ConvexHoles.SignatureWedges

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- The portion of an adjacent convex wedge up to its third B point
is an island. Four-holes checked within the six selected points are
therefore genuine four-holes for Observation 6 of Aichholzer et al. -/
theorem triple_wedge_island {A B : Finset (Space 2)} (h : Space 2 →ᵃ[ℝ] ℝ)
    (sep : ∀a∈A,∀b∈B,h a<h b) {c u v x y z : Space 2}
    (hc : c∈A) (hu : u∈A) (hv : v∈A) (hx : x∈B) (hy : y∈B) (hz : z∈B)
    (wx : x∈planarWedge c u v) (wy : y∈planarWedge c u v) (wz : z∈planarWedge c u v)
    (order : h x<h y) (order' : h y<h z)
    (adj : ∀a∈A,a∈planarWedge c u v → a=c ∨ a=u ∨ a=v)
    (first : ∀b∈B,b∈planarWedge c u v → h b≤h z → b=x ∨ b=y ∨ b=z) :
    HullIsland ({c,u,v,x,y,z}:Finset _) (A∪B) := by
  let M : Finset (Space 2) := {c,u,v,x,y,z}
  have sub : M⊆A∪B := by
    intro w mem
    simp only [M,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | apply mem_union_left; assumption | apply mem_union_right; assumption
  have wedge : convexHull ℝ (M:Set _)⊆planarWedge c u v := by
    apply convexHull_min _ (convex_planarWedge ..)
    obtain ⟨apex,left,right⟩ := wedge_vertices c u v
    intro w mem
    change w∈M at mem
    simp only [M,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have low : convexHull ℝ (M:Set _)⊆h ⁻¹' Set.Iic (h z) := by
    apply convexHull_min _ (Convex.affine_preimage h (convex_Iic _))
    intro w mem
    change h w≤h z
    change w∈M at mem
    simp only [M,mem_insert,mem_singleton] at mem
    rcases mem with e|e|e|e|e|e <;> rw [e]
    · exact (sep c hc z hz).le
    · exact (sep u hu z hz).le
    · exact (sep v hv z hz).le
    · exact (order.trans order').le
    · exact order'.le
  refine ⟨sub,?_⟩
  intro w member inside
  rcases mem_union.mp member with a|b
  · rcases adj w a (wedge inside) with e|e|e <;> simp [e]
  · rcases first w b (wedge inside) (low inside) with e|e|e <;> simp [e]

end
end ConvexHoles
