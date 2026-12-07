import ConvexHoles.TwoWedgeTransfer

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- The seven named points are exactly the configuration in the two sectors. -/
theorem first_window_points {A B : Finset (Space 2)} {c u m v p q r : Space 2} {i j : ℕ}
    (ca : c∈A) (hi : IndexedPrimitive A B c i m u) (lo : IndexedPrimitive A B c j v m)
    (pair : wedgeOccupants A B c i={p,q}) (one : wedgeOccupants A B c j={r}) :
    (A∪B).filter (·∈planarWedge c m u∪planarWedge c v m)={c,u,m,v,p,q,r} := by
  have upper := hi.right.symm.trans pair
  have lower := lo.right.symm.trans one
  have up {x} (hx : x∈({p,q}:Finset _)) : x∈B ∧ x∈planarWedge c m u := mem_filter.mp (upper ▸ hx)
  have low : r∈B ∧ r∈planarWedge c v m := mem_filter.mp (lower ▸ mem_singleton_self _)
  ext x
  constructor
  · intro xm
    obtain ⟨member,side⟩ := mem_filter.mp xm
    simp only [mem_insert,mem_singleton]
    rcases mem_union.mp member with xa|xb
    · rcases side with xw|xw
      · rcases hi.clean x xa xw with h|h|h <;> tauto
      · rcases lo.clean x xa xw with h|h|h <;> tauto
    · rcases side with xw|xw
      · have h := upper ▸ mem_filter.mpr ⟨xb,xw⟩
        simp only [mem_insert,mem_singleton] at h
        tauto
      · have h := lower ▸ mem_filter.mpr ⟨xb,xw⟩
        have eq := mem_singleton.mp h
        tauto
  · intro xm
    obtain ⟨uc,um,uu⟩ := wedge_vertices c m u
    obtain ⟨_,vv,_⟩ := wedge_vertices c v m
    have xp := up (x:=p) (by simp)
    have xq := up (x:=q) (by simp)
    simp only [mem_insert,mem_singleton] at xm
    rcases xm with h|h|h|h|h|h|h <;> subst x <;> apply mem_filter.mpr
    exacts [⟨mem_union_left _ ca,.inl uc⟩,⟨mem_union_left _ hi.last,.inl uu⟩,⟨mem_union_left _ hi.first,.inl um⟩,
      ⟨mem_union_left _ lo.first,.inr vv⟩,⟨mem_union_right _ xp.1,.inl xp.2⟩,⟨mem_union_right _ xq.1,.inl xq.2⟩,
      ⟨mem_union_right _ low.1,.inr low.2⟩]

theorem first_window_no_extension {A B H : Finset (Space 2)} {c u m v p q r s : Space 2} {i j : ℕ}
    (gp : GeneralPosition (A∪B)) (ca : c∈A) (sep : ∀a∈A,∀b∈B,a 0<b 0)
    (clear : ∀a∈A,a≠c → a 0≠c 0) (fm : c 0<m 0) (fv : c 0<v 0)
    (hi : IndexedPrimitive A B c i m u) (lo : IndexedPrimitive A B c j v m) (uv : u≠v)
    (pair : wedgeOccupants A B c i={p,q}) (one : wedgeOccupants A B c j={r})
    (marked : u∈H → ∃t∈H,t≠u ∧ t≠c ∧ t∈planarWedge c m u)
    (size : H.card=4) (both : (H∩A).Nonempty ∧ (H∩B).Nonempty) (sb : s∈B) (away : s∉H)
    (no : ¬(dividedHoles A B).Nonempty) :
    ¬(IsHole {c,u,m,v,p,q,r} H ∧ ConvexPosition (insert s H)) := by
  rintro ⟨hole,cv⟩
  rw [←first_window_points ca hi lo pair one] at hole
  have yes := two_wedge_hole_transfer gp ca sep clear fm fv hi lo uv hole marked
  exact no (divided_pentagon_of_convex_extension gp (mem_holes.mpr ⟨size,yes⟩) both (mem_union_right A sb) away cv)

end
end ConvexHoles
