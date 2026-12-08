import EvenDegeneracy.UWReplay

namespace EvenDegeneracy.UW.Prefix
open Finset Random
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s : ℕ} (F : Prefix V s)

/-- Observation 5.8. For a pivot on the principal side, its internal query sees
precisely the later principal vertices of that side. -/
theorem observation5_8 (B : Finset V) (includeB : B⊆F.targets.toFinset)
    (pre : List (Round V)) (r : Round V) (post : List (Round V))
    (split : F.tr=pre++r::post) (pivot : r.pivot∈B) :
    star r.pivot r.remaining ∩ potentialWithin B =
      star r.pivot ((post.map Round.pivot).toFinset ∩ B) := by
  have targetsEq : F.targets=pre.map Round.pivot ++ r.pivot::post.map Round.pivot := by
    rw [←F.all_pivots,split,List.map_append,List.map_cons]
  have nd := targetsEq ▸ F.nd
  have part := List.nodup_append.mp nd
  have noHelper (v : V) (hv : v∈B) : v∉(helpers pre).toFinset := by
    intro ha
    have ho : v∈F.order := by
      simp only [order,split,helpers,List.filterMap_append,List.mem_append]
      exact Or.inl (List.mem_toFinset.mp ha)
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ho
    exact F.outside _ (List.mem_toFinset.mp (includeB hv)) (F.cyclic j).1
  obtain ⟨ok,ord⟩ := prefix_pivots F.G F.B F.hs univ 0 F.targets pre r post split
  have live := (prefix_state F.G F.B F.hs univ 0 F.targets pre r post split).1
  rw [←ord] at live
  ext e
  rw [mem_inter,mem_star,mem_star]
  constructor
  · rintro ⟨⟨v,hv,eq⟩,internal⟩
    have vb : v∈B := by simpa [potentialWithin,pair_between_iff e eq,pivot] using internal
    have hvt := List.mem_toFinset.mp (includeB vb)
    rw [targetsEq,List.mem_append,List.mem_cons] at hvt
    rw [live,mem_sdiff,mem_union] at hv
    rcases hvt with earlier|equal|later
    · exact (hv.2 (.inl (List.mem_toFinset.mpr earlier))).elim
    · subst v; exact (e.property (eq ▸ Sym2.mk_isDiag_iff.mpr rfl)).elim
    · exact ⟨v,mem_inter.mpr ⟨List.mem_toFinset.mpr later,vb⟩,eq⟩
  · rintro ⟨v,hv,eq⟩
    obtain ⟨later,vb⟩ := mem_inter.mp hv
    refine ⟨⟨v,?_,eq⟩,(mem_between ..).mpr ⟨r.pivot,pivot,v,vb,eq⟩⟩
    rw [live,mem_sdiff]
    refine ⟨mem_univ _,fun h=>(mem_union.mp h).elim (fun prior=>?_) (noHelper _ vb)⟩
    exact part.2.2 v (List.mem_toFinset.mp prior) v (List.mem_cons_of_mem _ (List.mem_toFinset.mp later)) rfl

end
end EvenDegeneracy.UW.Prefix
