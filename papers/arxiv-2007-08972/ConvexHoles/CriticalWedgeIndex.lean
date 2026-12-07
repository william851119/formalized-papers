import ConvexHoles.CriticalWedgeCap
import ConvexHoles.CriticalInteriorIndex
import ConvexHoles.CriticalTerminalIndex

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

/-- Lemma 20 from its Lemma 18(i) input, in terms of the actual indexed
multiplicities on the separating line. The first and last wedges are
included if the left set has two outer vertices. -/
theorem critical_wedge_occupants {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (size : 6≤A.card) (apart : ∀x∈A,∀y∈B,x 0<y 0)
    (nb : ¬ConvexPosition B) (critical : CriticalSplit A B)
    {c : Space 2} (ca : c∈A) (inner : c∉(convexHull ℝ (A : Set _)).extremePoints ℝ)
    (clear : ∀a∈A,a≠c → a 0≠c 0) {i : ℕ} (inRange : i≤(forwardRays A c).card)
    (eligible : (0 < i ∧ i<(forwardRays A c).card) ∨ 2≤(outerIn A B).card)
    (eighteen : ThreeWedgeCap A B c) : (wedgeOccupants A B c i).card≤3 := by
  let h := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).toLinearMap.toAffineMap
  have gpA := generalPosition_subset gp (Finset.subset_union_left (s₁:=A) (s₂:=B))
  have bound {u v : Space 2} (ua : u∈A) (va : v∈A) (cu : c 0≠u 0) (cv : c 0≠v 0)
      (uv : u≠v) (clean : ∀x∈A,x∈planarWedge c u v → x=c ∨ x=u ∨ x=v)
      (covered : ∀x∈wedgeOccupants A B c i,x∈planarWedge c u v)
      (ok : (c 0<u 0 ∧ c 0<v 0) ∨ 2≤(outerIn A B).card) :
      (wedgeOccupants A B c i).card≤3 := by
    refine (Finset.card_le_card (t:=B.filter (·∈planarWedge c u v)) (fun x hx =>
      mem_filter.mpr ⟨(mem_filter.mp hx).1,covered x hx⟩)).trans ?_
    exact critical_wedge_cap gp size h apart nb critical ca ua va
      (fun eq => cu (congrArg (fun x : Space 2 => x 0) eq))
      (fun eq => cv (congrArg (fun x : Space 2 => x 0) eq)) uv inner clean ok eighteen
  by_cases inside : 0 < i ∧ i<(forwardRays A c).card
  · rcases (wedgeOccupants A B c i).eq_empty_or_nonempty with empty|occ
    · simp [empty]
    obtain ⟨u,ua,v,va,cu,cv,uv,clean,covered⟩ :=
      interior_index_sector gpA ca (apart c ca) inside.1 inside.2 occ
    exact bound ua va cu.ne cv.ne uv clean covered (Or.inl ⟨cu,cv⟩)
  have two := eligible.resolve_left inside
  by_cases first : i=0
  · subst i
    obtain ⟨u,ua,v,va,ul,vr,clean,covered⟩ := upper_index_sector gpA ca (apart c ca) inner clear
    exact bound va ua vr.ne ul.ne.symm
      (fun eq => (ul.trans vr).ne.symm (congrArg (fun x : Space 2 => x 0) eq)) clean covered (Or.inr two)
  have last : i=(forwardRays A c).card := by omega
  subst i
  obtain ⟨u,ua,v,va,ul,vr,clean,covered⟩ := lower_index_sector gpA ca (apart c ca) inner clear
  exact bound ua va ul.ne.symm vr.ne
    (fun eq => (ul.trans vr).ne (congrArg (fun x : Space 2 => x 0) eq)) clean covered (Or.inr two)

end
end ConvexHoles
