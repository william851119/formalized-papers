import ConvexHoles.CriticalOuter
import ConvexHoles.CrossingHole

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

theorem CriticalSplit.symm {A B : Finset (Space 2)} (h : CriticalSplit A B) : CriticalSplit B A := by
  intro x hx vertex
  rw [Finset.union_comm] at hx vertex
  exact (h x hx vertex).symm

/-- Claims 22.3–22.4 of Aichholzer et al. An earlier point outside a
three-point wedge would put its middle point in a triangle (Claim 22.2).
Criticality would then force two different pairs of outer vertices. -/
theorem triple_wedge_first {A B : Finset (Space 2)} (f : Space 2 →ₗ[ℝ] ℝ)
    (inj : Set.InjOn f (B:Set _)) (sep : ∀a∈A,∀b∈B,f a<f b)
    (dis : Disjoint A B) (crit : CriticalSplit A B) (na : ¬ConvexPosition A)
    (two : (outerIn B A).card=2) (size : 5≤B.card)
    {b₁ b₂ b₃ : Space 2} (h₁ : b₁∈B) (h₂ : b₂∈B) (h₃ : b₃∈B)
    (l₁ : f b₁<f b₂) (l₂ : f b₂<f b₃) (inner : b₁∉outerIn B A)
    (triangle : ∀z∈B,z∉({b₁,b₂,b₃}:Finset _) → f z<f b₃ →
      b₂∈convexHull ℝ ({b₁,b₃,z}:Set _)) :
    ∀z∈B,z∉({b₁,b₂,b₃}:Finset _) → f b₃<f z := by
  let T : Finset (Space 2) := {b₁,b₂,b₃}
  have diff₁ : b₁≠b₂ := fun e => l₁.ne (congrArg f e)
  have diff₂ : b₂≠b₃ := fun e => l₂.ne (congrArg f e)
  have diff₃ : b₁≠b₃ := fun e => (l₁.trans l₂).ne (congrArg f e)
  have card : T.card=3 := by simp [T,diff₁,diff₂,diff₃]
  have endpoints (z) (hz : z∈B) (outside : z∉T) (low : f z<f b₃) :
      outerIn B A={b₃,z} := by
    have zb₂ : z≠b₂ := by intro e; exact outside (e ▸ (by simp [T]))
    have sub : ({b₁,b₃,z}:Finset _)⊆B.erase b₂ := insert_subset (mem_erase.mpr ⟨diff₁,h₁⟩)
      (insert_subset (mem_erase.mpr ⟨diff₂.symm,h₃⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨zb₂,hz⟩)))
    have inc := critical_vertices_subset crit.symm dis.symm na h₂ sub (by simpa using triangle z hz outside low)
    apply eq_of_subset_of_card_le _ ((card_insert_le ..).trans (by simp [two]))
    intro w hw
    have := inc hw
    simp only [mem_insert,mem_singleton] at this ⊢
    exact this.elim (fun e => (inner (e ▸ hw)).elim) id
  intro z hz outside
  by_contra! small
  have zb₃ : z≠b₃ := by intro e; exact outside (e ▸ (by simp [T]))
  have strict := small.lt_of_ne (fun eq => zb₃ (inj hz h₃ eq))
  have ez := endpoints z hz outside strict
  obtain ⟨v,hv,max⟩ := exists_max_image B f ⟨b₃,h₃⟩
  have extreme : v∈outerIn B A := by
    refine mem_filter.mpr ⟨hv,vertex_of_strict_max (B∪A) f.toAffineMap (mem_union_left _ hv) ?_⟩
    intro y hy ne
    rcases mem_union.mp hy with byB|byA
    · exact (max y byB).lt_of_ne (fun same => ne (inj byB hv same))
    · exact sep y byA v hv
  have vmax := max b₃ h₃
  have eq : v=b₃ := by
    rw [ez,mem_insert,mem_singleton] at extreme
    exact extreme.resolve_right (fun e => strict.not_ge (e ▸ vmax))
  obtain ⟨y,hy,yo⟩ : ∃y∈B,y∉insert z T := by
    by_contra! cover
    have h := card_le_card (show B⊆insert z T from cover)
    have := card_insert_le z T
    omega
  have yT : y∉T := fun h => yo (mem_insert_of_mem h)
  have below : f y<f b₃ := by
    have t := max y hy
    rw [eq] at t
    apply t.lt_of_ne
    intro same
    exact yT (inj hy h₃ same ▸ (by simp [T]))
  have e := endpoints y hy yT below
  have zz : z∈outerIn B A := ez ▸ (by simp)
  rw [e,mem_insert,mem_singleton] at zz
  exact zz.elim zb₃ (fun zy => yo (mem_insert.mpr (Or.inl zy.symm)))

end
end ConvexHoles
