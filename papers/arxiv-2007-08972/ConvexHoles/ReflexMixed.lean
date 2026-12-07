import ConvexHoles.ReflexLeft

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

/-- With one backward bounding ray and one forward bounding ray, all
retained points except the backward boundary vertex lie in one closed
half-plane. Its points form an island, even when the full window is reflex. -/
theorem mixed_reflex_halfplane {A B : Finset (Space 2)}
    {c u v : Space 2} (K : ReflexCoordinates c u v) (ca : c∈A)
    (L : Space 2 →ᵃ[ℝ] ℝ) (sep : ∀x∈A,∀y∈B,L x<L y) (ul : L u<L c) (vr : L c<L v)
    (forward : ∀x∈A,x∈reflexWedge c u v → x≠c → x≠u → x≠v → L c<L x) :
    ∀x∈A∪B,x∈reflexWedge c u v → x≠u → K.α x≤0 := by
  intro x xm xw xu
  by_cases xc : x=c
  · exact xc ▸ K.αc.le
  by_cases xv : x=v
  · exact xv ▸ K.αv.le
  have right := (mem_union.mp xm).elim (fun h=>forward x h xw xc xu xv) (fun b=>sep c ca x b)
  obtain le|le := (K.wide x).mp xw
  · exact le
  · by_contra! pos
    nlinarith only [K.eval L x,right,mul_neg_of_pos_of_neg pos (sub_neg.mpr ul),
      mul_nonpos_of_nonpos_of_nonneg le (sub_nonneg.mpr vr.le)]

/-- If a local hole avoids the backward boundary point, it is itself
empty in the full configuration. -/
theorem mixed_reflex_avoiding {A B H : Finset (Space 2)} {c u v : Space 2}
    (K : ReflexCoordinates c u v) (localHole : H∈dividedHoles
      (A.filter (·∈reflexWedge c u v)) (B.filter (·∈reflexWedge c u v)))
    (away : u∉H) (side : ∀x∈A∪B,x∈reflexWedge c u v → x≠u → K.α x≤0) :
    H∈dividedHoles A B := by
  let W := reflexWedge c u v
  obtain ⟨hole,a,b⟩ := mem_filter.mp localHole
  obtain ⟨size,sub,cv,empty⟩ := mem_holes.mp hole
  have un : (A.filter (·∈W))∪(B.filter (·∈W))=(A∪B).filter (·∈W) := by simp [filter_union]
  change H⊆A.filter (·∈W) ∪ B.filter (·∈W) at sub
  rw [un] at sub
  have hs : (H : Set (Space 2)) ⊆ K.α ⁻¹' Set.Iic 0 := fun x hx =>
    side x (mem_filter.mp (sub hx)).1 (mem_filter.mp (sub hx)).2 (fun e=>away (e ▸ hx))
  have lift {D : Finset (Space 2)} (yes : (H∩D.filter (·∈W)).Nonempty) : (H∩D).Nonempty := by
    obtain ⟨y,m⟩ := yes
    exact ⟨y,mem_inter.mpr ⟨(mem_inter.mp m).1,(mem_filter.mp (mem_inter.mp m).2).1⟩⟩
  refine mem_filter.mpr ⟨mem_holes.mpr ⟨size,sub.trans (filter_subset ..),cv,Set.disjoint_left.mpr ?_⟩,lift a,lift b⟩
  intro x xv inside
  have xside := convexHull_min hs (Convex.affine_preimage K.α (convex_Iic _)) (interior_subset inside)
  have xw := (K.wide x).mpr (.inl xside)
  apply Set.disjoint_left.mp empty _ inside
  exact un.symm ▸ (mem_filter.mpr ⟨xv,xw⟩)

/-- All divided pentagons in a mixed reflex window transfer if an existing
left vertex remains after deleting its backward boundary point. -/
theorem mixed_reflex_retains_left {A B H : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    {c u v : Space 2} (K : ReflexCoordinates c u v) (ua : u∈A) (dis : Disjoint A B)
    (localHole : H∈dividedHoles (A.filter (·∈reflexWedge c u v)) (B.filter (·∈reflexWedge c u v)))
    (side : ∀x∈A∪B,x∈reflexWedge c u v → x≠u → K.α x≤0)
    (remains : ((H.erase u)∩A).Nonempty) : (dividedHoles A B).Nonempty := by
  by_cases member : u∈H
  · apply reflex_apex_replacement gp _ localHole member ua dis _ (fun empty=> (empty remains).elim)
    intro p hp
    have sub : (↑(H.erase u) : Set _) ⊆ K.α ⁻¹' Set.Iic 0 := by
      intro x xh
      obtain ⟨xu,m⟩ := mem_erase.mp xh
      have h := (mem_holes.mp (mem_filter.mp localHole).1).2.1 m
      rcases mem_union.mp h with am|bm
      · exact side x (mem_union_left B (mem_filter.mp am).1) (mem_filter.mp am).2 xu
      · exact side x (mem_union_right A (mem_filter.mp bm).1) (mem_filter.mp bm).2 xu
    exact (K.wide p).mpr (.inl (convexHull_min sub (Convex.affine_preimage _ (convex_Iic _)) hp))
  · exact ⟨H,mixed_reflex_avoiding K localHole member side⟩

end
end ConvexHoles
