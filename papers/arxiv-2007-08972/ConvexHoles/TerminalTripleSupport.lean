import ConvexHoles.ReflexMixed
import ConvexHoles.CriticalFanOrder

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

/-- In a reflex window, any convex subsector touching the backward
boundary has nonpositive second coordinate throughout. -/
theorem terminal_sector_side {c u v a b : Space 2} (K : ReflexCoordinates c u v)
    (sub : planarWedge c a b ⊆ reflexWedge c u v) (uj : u∈planarWedge c a b)
    {p : Space 2} (pj : p∈planarWedge c a b) : K.β p≤0 := by
  let r := |K.α p|+1
  let x := c+r • (u-c)+(1:ℝ) • (p-c)
  have xj := planarWedge_subset_of_endpoints uj pj (show x∈planarWedge c u p from
    ⟨r,1,by dsimp [r]; positivity,zero_le_one,rfl⟩)
  have signs := (K.wide x).mp (sub xj)
  have ax : K.α x=r+K.α p := by
    dsimp only [x]
    rw [affine_on_coordinates K.α c u p r 1,K.αc,K.αu]
    ring
  have bx : K.β x=K.β p := by
    dsimp only [x]
    rw [affine_on_coordinates K.β c u p r 1,K.βc,K.βu]
    ring
  rcases signs with bad|yes
  · rw [ax] at bad
    dsimp [r] at bad
    linarith [neg_le_abs (K.α p)]
  · rwa [bx] at yes

/-- A local hole containing the backward vertex and one point of the
terminal subsector remains empty in the entire configuration. -/
theorem terminal_marked_hole {V H : Finset (Space 2)} (gp : GeneralPosition V)
    {c u v t : Space 2} (K : ReflexCoordinates c u v) (cv : c∈V)
    (cu : c≠u) (uh : u∈H) (th : t∈H) (tu : t≠u) (tc : t≠c)
    (tb : K.β t≤0) (side : ∀x∈V,x∈reflexWedge c u v → x≠u → K.α x≤0)
    (hole : IsHole (V.filter (·∈reflexWedge c u v)) H) : IsHole V H := by
  have cc : c∈V.filter (·∈reflexWedge c u v) := mem_filter.mpr ⟨cv,(K.wide c).mpr (.inl K.αc.le)⟩
  obtain ⟨f,positive⟩ := angular_support (generalPosition_subset gp (filter_subset ..)) hole cc
  have ax (x) (xh : x∈H) := side x (mem_filter.mp (hole.1 xh)).1 (mem_filter.mp (hole.1 xh)).2
  have fu := sub_pos.mpr (positive u uh cu.symm)
  have fv : f v-f c<0 := by
    by_contra! nn
    nlinarith only [K.eval f t,positive t th tc,
      mul_nonpos_of_nonpos_of_nonneg (ax t th tu) fu.le,mul_nonpos_of_nonpos_of_nonneg tb nn]
  have stay : (H : Set (Space 2)) ⊆ K.β ⁻¹' Set.Iic 0 := by
    intro x xh
    change K.β x≤0
    by_cases xu : x=u
    · exact xu ▸ K.βu.le
    by_cases xc : x=c
    · exact xc ▸ K.βc.le
    by_contra! pos
    nlinarith only [K.eval f x,positive x xh xc,mul_nonpos_of_nonpos_of_nonneg (ax x xh xu) fu.le,
      mul_neg_of_pos_of_neg pos fv]
  refine ⟨hole.1.trans (filter_subset ..),hole.2.1,Set.disjoint_left.mpr ?_⟩
  intro x xv inside
  have xs := convexHull_min stay (Convex.affine_preimage K.β (convex_Iic _)) (interior_subset inside)
  exact Set.disjoint_left.mp hole.2.2 (mem_filter.mpr ⟨xv,(K.wide x).mpr (.inr xs)⟩) inside

theorem terminal_marked_transfer {A B H : Finset (Space 2)}
    (gp : GeneralPosition (A∪B)) {c u v t : Space 2} (K : ReflexCoordinates c u v)
    (ca : c∈A) (cu : c≠u) (uh : u∈H) (th : t∈H) (tu : t≠u) (tc : t≠c)
    (tb : K.β t≤0) (side : ∀x∈A∪B,x∈reflexWedge c u v → x≠u → K.α x≤0)
    (localHole : H∈dividedHoles (A.filter (·∈reflexWedge c u v)) (B.filter (·∈reflexWedge c u v))) :
    H∈dividedHoles A B := by
  let W := reflexWedge c u v
  obtain ⟨h,l,r⟩ := mem_filter.mp localHole
  obtain ⟨five,hole⟩ := mem_holes.mp h
  have local_ : IsHole ((A∪B).filter (·∈W)) H := by simpa only [Finset.filter_union] using hole
  have global := terminal_marked_hole gp K (mem_union_left B ca) cu uh th tu tc tb side local_
  have promote {D : Finset (Space 2)} (m : (H∩D.filter (·∈W)).Nonempty) : (H∩D).Nonempty :=
    m.mono (inter_subset_inter_left (filter_subset ..))
  exact mem_filter.mpr ⟨mem_holes.mpr ⟨five,global⟩,promote l,promote r⟩

/-- In Claim 22.5 the five-point truncation contains the first three
right points in the distinguished terminal sector. Any divided pentagon
survives in the original configuration, possibly by replacing one vertex. -/
theorem terminal_clipped_transfer {A B F T : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    {c u v a b : Space 2} (K : ReflexCoordinates c u v)
    (ca : c∈A) (ua : u∈A) (cu : c≠u) (dis : Disjoint A B)
    (side : ∀x∈A∪B,x∈reflexWedge c u v → x≠u → K.α x≤0)
    (ft : T⊆F) (fb : F⊆B) (room : F.card-T.card<4)
    (tj : ∀p∈T,p∈planarWedge c a b) (uj : u∈planarWedge c a b)
    (sub : planarWedge c a b ⊆ reflexWedge c u v)
    (retain : dividedHoles (A.filter (·∈reflexWedge c u v)) F ⊆
      dividedHoles (A.filter (·∈reflexWedge c u v)) (B.filter (·∈reflexWedge c u v))) :
    (dividedHoles (A.filter (·∈reflexWedge c u v)) F).Nonempty → (dividedHoles A B).Nonempty := by
  rintro ⟨H,Hloc⟩
  have localHole := retain Hloc
  by_cases uh : u∈H
  · by_cases left : ((H.erase u)∩A).Nonempty
    · exact mixed_reflex_retains_left gp K ua dis localHole side left
    have h := mem_holes.mp (mem_filter.mp Hloc).1
    have inside : H.erase u⊆F := by
      intro x xm
      rcases mem_union.mp (h.2.1 (mem_erase.mp xm).2) with am|fm
      · exact False.elim (left ⟨x,mem_inter.mpr ⟨xm,(mem_filter.mp am).1⟩⟩)
      · exact fm
    have hit : ((H.erase u)∩T).Nonempty := by
      by_contra absent
      have subset : H.erase u⊆F\T := fun x xm=>mem_sdiff.mpr ⟨inside xm,fun xt=>absent ⟨x,mem_inter.mpr ⟨xm,xt⟩⟩⟩
      have card := Finset.card_le_card subset
      rw [card_erase_of_mem uh,h.1,card_sdiff_of_subset ft] at card
      omega
    obtain ⟨t,tm⟩ := hit
    obtain ⟨te,tt⟩ := mem_inter.mp tm
    have tc : t≠c := fun e=>Finset.disjoint_left.mp dis ca (e ▸ fb (ft tt))
    exact ⟨H,terminal_marked_transfer gp K ca cu uh (mem_erase.mp te).2 (mem_erase.mp te).1 tc
      (terminal_sector_side K sub uj (tj t tt)) side localHole⟩
  · exact ⟨H,mixed_reflex_avoiding K localHole uh side⟩

end
end ConvexHoles
