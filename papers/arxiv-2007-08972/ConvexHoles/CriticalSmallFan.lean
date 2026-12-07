import ConvexHoles.ProtectedWindow
import ConvexHoles.UniqueHeavyWedge
import ConvexHoles.CriticalWedgeSums

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- In Proposition 22 a small forward fan cannot have a sector containing
the first three right points. Retain its two bounding rays and center in
a six-point left restriction. At most one of the two boundary points
needs to be protected beyond the vertical cut. -/
theorem critical_right_count_short (sixFive : FiniteWedgeBound 6 5 false false)
    {A B : Finset (Space 2)} {c : Space 2} (gp : GeneralPosition (A∪B)) (ca : c∈A)
    (sep : ∀a∈A,∀b∈B,a 0<b 0)
    (inj : Set.InjOn (fun x : Space 2=>x 0) ((A∪B : Finset _):Set _))
    (inner : c∉(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (crit : CriticalSplit A B) (na : ¬ConvexPosition A) (two : (outerIn B A).card=2)
    (leftSize : 6≤A.card) (rightSize : 6≤B.card) (none : ¬(dividedHoles A B).Nonempty)
    (short : (forwardRays A c).card≤3)
    (pairs : NoDoubleRun (fun k=>(wedgeOccupants A B c k).card) ((forwardRays A c).card+1)) :
    B.card≤A.card := by
  let L := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).toLinearMap
  have leftInj := inj.mono (coe_subset.mpr (Finset.subset_union_left (s₁:=A) (s₂:=B)))
  have rightInj := inj.mono (coe_subset.mpr (Finset.subset_union_right (s₁:=A) (s₂:=B)))
  have clear (a) (aa : a∈A) (ne : a≠c) : a 0≠c 0 := fun e=>ne (leftInj aa ca e)
  have cap (k) (valid : k<(forwardRays A c).card+1) : (wedgeOccupants A B c k).card≤2 := by
    by_contra! heavy
    obtain ⟨T,tf,three,first⟩ := heavy_index_first_three gp ca sep inj inner crit na two (by omega) none
      (Nat.le_of_lt_succ valid) heavy
    have nT : T.Nonempty := card_pos.mp (by omega)
    obtain ⟨u,ua,v,va,pos,adj,eq⟩ := occupant_sector_eq gp ca sep inner clear (Nat.le_of_lt_succ valid) (nT.mono tf)
    have tb (x) (xt : x∈T) : x∈B := (mem_filter.mp (tf xt)).1
    have sector (x) (xt : x∈T) : x∈planarWedge c u v := by
      have hit : x∈B.filter (·∈planarWedge c u v) := eq ▸ tf xt
      exact (mem_filter.mp hit).2
    have forward : c 0≤u 0 ∨ c 0≤v 0 := by
      by_contra! behind
      change L u<L c ∧ L v<L c at behind
      obtain ⟨x,xt⟩ := nT
      obtain ⟨r,s,hr,hs,point⟩ := sector x xt
      have height := congrArg L point
      change L x=L (c+r • (u-c)+s • (v-c)) at height
      simp only [map_add,map_smul,map_sub,smul_eq_mul] at height
      have right : L c<L x := sep c ca x (tb x xt)
      nlinarith only [height,right,mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr behind.1.le),
        mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr behind.2.le)]
    have cut : ∃ C⊆A,C.card=6 ∧ c∈C ∧ u∈C ∧ v∈C ∧
        ((dividedHoles C B).Nonempty → (dividedHoles A B).Nonempty) := by
      rcases forward with uf|vf
      · obtain ⟨C,sub,count,vC,keep,lift⟩ := protected_six_window gp ca va sep leftInj leftSize short
        exact ⟨C,sub,count,keep c ca le_rfl,keep u ua uf,vC,lift⟩
      · obtain ⟨C,sub,count,uC,keep,lift⟩ := protected_six_window gp ca ua sep leftInj leftSize short
        exact ⟨C,sub,count,keep c ca le_rfl,uC,keep v va vf,lift⟩
    obtain ⟨C,sub,count,cC,uC,vC,lift⟩ := cut
    have cu : c≠u := fun e=>by simp [e,planarOrientation] at pos
    have cv : c≠v := fun e=>by simp [e] at pos
    have uv : u≠v := fun e=>by simp [e] at pos
    have small := claim_twenty_two_five sixFive C B (generalPosition_subset gp (Finset.union_subset_union sub (Finset.Subset.refl B)))
      L (fun a ac=>sep a (sub ac)) rightInj (fun hx=>none (lift hx)) Set.univ (by simpa using count)
      (by simp) (by simpa using cC) (by simpa using uC) (by simpa using vC) cu cv uv
      (fun x xm=>adj x (sub (by simpa using xm))) (Set.subset_univ _) T (fun _ xt=>tb _ xt) three sector first
    have bound : B.card≤4 := by simpa using small
    omega
  rw [←sum_wedge_occupants A B c]
  exact (wedge_run_sum _ _ cap pairs).trans (by omega)

end
end ConvexHoles
