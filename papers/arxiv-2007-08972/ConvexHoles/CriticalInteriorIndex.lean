import ConvexHoles.CriticalFanChart
import ConvexHoles.WedgeBoundary

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

/-- Every occupied nonterminal index is represented by two consecutive
forward rays. Both boundary rays are genuine points of the left set. -/
theorem interior_index_sector {A B : Finset (Space 2)} {c : Space 2} (gp : GeneralPosition A)
    (ca : c∈A) (apart : ∀x∈B,c 0<x 0) {i : ℕ} (ipos : 0 < i)
    (small : i<(forwardRays A c).card) (occ : (wedgeOccupants A B c i).Nonempty) :
    ∃u∈A,∃v∈A,c 0<u 0 ∧ c 0<v 0 ∧ u≠v ∧
      (∀x∈A,x∈planarWedge c u v → x=c ∨ x=u ∨ x=v) ∧
      ∀x∈wedgeOccupants A B c i,x∈planarWedge c u v := by
  obtain ⟨p,ph⟩ := occ
  obtain ⟨_,pi⟩ := mem_filter.mp ph
  let R := forwardRays A c
  let L := R.filter (fun a => raySlope c a≤raySlope c p)
  let H := R.filter (fun a => raySlope c p<raySlope c a)
  have hi : H.card=i := pi
  have hn : H.Nonempty := card_pos.mp (hi ▸ ipos)
  have ln : L.Nonempty := by
    by_contra emp
    have he : H=R := filter_eq_self.mpr (fun a ar => by
      exact lt_of_not_ge (fun le => emp ⟨a,mem_filter.mpr ⟨ar,le⟩⟩))
    rw [←hi,he] at small
    exact (lt_irrefl R.card) small
  obtain ⟨u,ul,um⟩ := exists_max_image L (raySlope c) ln
  obtain ⟨v,vh,vm⟩ := exists_min_image H (raySlope c) hn
  obtain ⟨ur,up⟩ := mem_filter.mp ul
  obtain ⟨vr,pv⟩ := mem_filter.mp vh
  obtain ⟨ua,cu⟩ := mem_filter.mp ur
  obtain ⟨va,cv⟩ := mem_filter.mp vr
  have ord := up.trans_lt pv
  refine ⟨u,ua,v,va,cu,cv,fun e => ord.ne (congrArg (raySlope c) e),?_,?_⟩
  · intro x xa xw
    rcases critical_wedge_forward (LinearEquiv.refl ℝ (Space 2)) cu cv xw with e|xr
    · exact Or.inl e
    change c 0<x 0 at xr
    obtain ⟨ux,xv⟩ := (wedge_as_slope_interval cu cv xr ord).mp xw
    have xR : x∈R := mem_filter.mpr ⟨xa,xr⟩
    by_cases xp : raySlope c x≤raySlope c p
    · exact Or.inr (Or.inl (not_ne_iff.mp (fun ne => raySlope_ne gp ca xa ua xr.ne cu.ne ne
        ((um x (mem_filter.mpr ⟨xR,xp⟩)).antisymm ux))))
    · have eq := xv.antisymm (vm x (mem_filter.mpr ⟨xR,lt_of_not_ge xp⟩))
      exact Or.inr (Or.inr (not_ne_iff.mp (fun ne => raySlope_ne gp ca xa va xr.ne cv.ne ne eq)))
  · intro x hx
    obtain ⟨xb,xi⟩ := mem_filter.mp hx
    have same := (wedgeIndex_eq_iff A c x p).mp (xi.trans pi.symm)
    exact (wedge_as_slope_interval cu cv (apart x xb) ord).mpr
      ⟨le_of_not_gt (fun lt => up.not_gt ((same u ur).mp lt)), ((same v vr).mpr pv).le⟩

end
end ConvexHoles
