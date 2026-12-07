import ConvexHoles.CriticalWedgeIndex

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- The right-hand points of a primitive convex sector have the same
index, including when one of its boundary rays points backward. -/
theorem primitive_wedge_index {A B : Finset (Space 2)} {c u v : Space 2}
    (gp : GeneralPosition (A∪B)) (sep : ∀a∈A,∀b∈B,a 0<b 0)
    (ca : c∈A) (ua : u∈A) (va : v∈A) (ori : 0<planarOrientation c u v)
    (adj : ∀a∈A,a∈planarWedge c u v → a=c ∨ a=u ∨ a=v)
    {p q : Space 2} (pb : p∈B) (qb : q∈B) (pw : p∈planarWedge c u v)
    (qw : q∈planarWedge c u v) : wedgeIndex A c p=wedgeIndex A c q := by
  have noBetween (p q : Space 2) (pb : p∈B) (qb : q∈B) (pw : p∈planarWedge c u v)
      (qw : q∈planarWedge c u v) (a : Space 2) (ar : a∈forwardRays A c)
      (pa : raySlope c p<raySlope c a) (aq : raySlope c a≤raySlope c q) : False := by
    obtain ⟨aa,right⟩ := mem_filter.mp ar
    have pr := sep c ca p pb
    have qr := sep c ca q qb
    have aw := (wedge_as_slope_interval pr qr right (pa.trans_le aq)).mpr ⟨pa.le,aq⟩
    rcases adj a aa (planarWedge_subset_of_endpoints pw qw aw) with ac|au|av
    · exact right.ne (congrArg (fun x : Space 2=>x 0) ac.symm)
    · subst a
      have side := ((mem_wedge_iff_sides ori).mp pw).1
      rw [orientation_eq_slope_difference right.ne pr.ne] at side
      exact (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr right) (sub_pos.mpr pr)) (sub_neg.mpr pa)).not_ge side
    · subst a
      have qv : q≠v := fun eq=>(sep v va q qb).ne (congrArg (fun x : Space 2=>x 0) eq.symm)
      have diff := raySlope_ne gp (mem_union_left _ ca) (mem_union_right _ qb) (mem_union_left _ va)
        qr.ne right.ne qv
      have side := ((mem_wedge_iff_sides ori).mp qw).2
      rw [orientation_eq_slope_difference qr.ne right.ne] at side
      exact (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr qr) (sub_pos.mpr right))
        (sub_neg.mpr (lt_of_le_of_ne aq diff.symm))).not_ge side
  apply (wedgeIndex_eq_iff ..).mpr
  intro a ar
  exact ⟨fun pa=>lt_of_not_ge (noBetween p q pb qb pw qw a ar pa),
    fun qa=>lt_of_not_ge (noBetween q p qb pb qw pw a ar qa)⟩

/-- Each occupied index is exactly the set of right-hand points in a
primitive geometric sector. -/
theorem occupant_sector_eq {A B : Finset (Space 2)} {c : Space 2} (gp : GeneralPosition (A∪B))
    (ca : c∈A) (apart : ∀x∈A,∀y∈B,x 0<y 0)
    (inner : c∉(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (clear : ∀a∈A,a≠c → a 0≠c 0) {i : ℕ} (range : i≤(forwardRays A c).card)
    (occ : (wedgeOccupants A B c i).Nonempty) :
    ∃u∈A,∃v∈A,0<planarOrientation c u v ∧
      (∀x∈A,x∈planarWedge c u v → x=c ∨ x=u ∨ x=v) ∧
      wedgeOccupants A B c i=B.filter (·∈planarWedge c u v) := by
  have gpA := generalPosition_subset gp (Finset.subset_union_left (s₁:=A) (s₂:=B))
  obtain ⟨p,pi⟩ := occ
  have both {u v : Space 2} (ua : u∈A) (va : v∈A) (ori : 0<planarOrientation c u v)
      (adj : ∀x∈A,x∈planarWedge c u v → x=c ∨ x=u ∨ x=v)
      (cov : ∀x∈wedgeOccupants A B c i,x∈planarWedge c u v) :
      wedgeOccupants A B c i=B.filter (·∈planarWedge c u v) := by
    ext x
    constructor
    · exact fun xi=>mem_filter.mpr ⟨(mem_filter.mp xi).1,cov x xi⟩
    · intro mem
      obtain ⟨xb,xw⟩ := mem_filter.mp mem
      exact mem_filter.mpr ⟨xb,(primitive_wedge_index gp apart ca ua va ori adj xb (mem_filter.mp pi).1
        xw (cov _ pi)).trans (mem_filter.mp pi).2⟩
  have unorient {u v : Space 2} (ua : u∈A) (va : v∈A)
      (cu : c≠u) (cv : c≠v) (uv : u≠v)
      (adj : ∀x∈A,x∈planarWedge c u v → x=c ∨ x=u ∨ x=v)
      (cov : ∀x∈wedgeOccupants A B c i,x∈planarWedge c u v) :
      ∃u∈A,∃v∈A,0<planarOrientation c u v ∧
        (∀x∈A,x∈planarWedge c u v → x=c ∨ x=u ∨ x=v) ∧
        wedgeOccupants A B c i=B.filter (·∈planarWedge c u v) := by
    rcases lt_or_gt_of_ne (orientation_nonzero gpA ca ua va cu cv uv) with neg|pos
    · have pos : 0<planarOrientation c v u := by rw [orientation_swap]; linarith
      have rev (x) (xa : x∈A) (mem : x∈planarWedge c v u) : x=c ∨ x=v ∨ x=u := by
        rcases adj x xa (wedge_swap c u v ▸ mem) with h|h|h <;> tauto
      exact ⟨v,va,u,ua,pos,rev,both va ua pos rev (fun x xi=>wedge_swap c u v ▸ cov x xi)⟩
    · exact ⟨u,ua,v,va,pos,adj,both ua va pos adj cov⟩
  have ne {a b : Space 2} (ab : a 0≠b 0) : a≠b := fun eq=>ab (congrArg (fun x : Space 2=>x 0) eq)
  by_cases mid : 0 < i ∧ i < (forwardRays A c).card
  · obtain ⟨u,ua,v,va,cu,cv,uv,adj,cov⟩ :=
      interior_index_sector gpA ca (apart c ca) mid.1 mid.2 ⟨p,pi⟩
    exact unorient ua va (ne cu.ne) (ne cv.ne) uv adj cov
  by_cases zero : i=0
  · subst i
    obtain ⟨u,ua,v,va,ul,vr,adj,cov⟩ := upper_index_sector gpA ca (apart c ca) inner clear
    exact unorient va ua (ne vr.ne) (ne ul.ne.symm) (ne (ul.trans vr).ne.symm) adj cov
  have end_ : i=(forwardRays A c).card := by omega
  subst i
  obtain ⟨u,ua,v,va,ul,vr,adj,cov⟩ := lower_index_sector gpA ca (apart c ca) inner clear
  exact unorient ua va (ne ul.ne.symm) (ne vr.ne) (ne (ul.trans vr).ne) adj cov

end
end ConvexHoles
