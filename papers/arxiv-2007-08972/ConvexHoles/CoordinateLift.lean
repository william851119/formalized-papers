import ConvexHoles.HeightSchedule

namespace ConvexHoles
open Set Finset
open scoped Classical Topology
noncomputable section
variable {d D m : ℕ}

def addCoordinate (a : BinaryPoint D m → Space d) (i : Fin D) (seed : ℝ)
    (x : BinaryPoint D m) : Space (d+1) :=
  appendHeight (a x) (bitHeight (coordinateWeight (Finset.univ.image a) seed) m (x i).val)

@[simp] theorem dropHeight_addCoordinate (a : BinaryPoint D m → Space d) (i : Fin D) (seed : ℝ)
    (x : BinaryPoint D m) : dropHeight d (addCoordinate a i seed x)=a x := by
  simp [addCoordinate]

theorem coordinate_lift (a : BinaryPoint D m → Space d) (i : Fin D) (seed : ℝ)
    {S U : Finset (BinaryPoint D m)} (cut : HortonFork i S U) {y : BinaryPoint D m}
    (target : (cut.core.child (!cut.branch)).Matches (y i))
    (inside : a y∈convInterior (a '' (S : Set (BinaryPoint D m)))) :
    addCoordinate a i seed y∈convInterior (addCoordinate a i seed '' (U : Set (BinaryPoint D m))) := by
  letI : DecidableEq (Space (d+1)) := Classical.decEq _
  let G := Finset.univ.image a
  let F := addCoordinate a i seed
  let half := prefixHalf G seed m
  have mem {x : BinaryPoint D m} {p : Prefix} {b : Bool} (hx : (p.child b).Matches (x i)) :
      F x∈half p b := prefixHalf_mem G seed (Finset.mem_image_of_mem a (Finset.mem_univ x)) hx
  let T := S.image F
  have DT : dropHeight d '' (T : Set (Space (d+1)))=a '' (S : Set (BinaryPoint D m)) := by
    simp only [T,Finset.coe_image,Set.image_image,F,dropHeight_addCoordinate]
  have ins : dropHeight d (F y)∈convInterior (dropHeight d '' (T : Set (Space (d+1)))) := by
    rwa [DT,show dropHeight d (F y)=a y from dropHeight_addCoordinate ..]
  let b := cut.branch
  have inner := prefixHalves_separated G seed m cut.core (!b)
  simp only [Bool.not_not] at inner
  have prj := (dropHeight_project b _ _).1 ins
  have cover : T⊆half cut.core (!b)∪half cut.core b := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    have cj := cut.common z hz
    have short : cut.core.len<m := by
      have h := target.1
      change cut.core.len+1≤m at h
      omega
    rcases Prefix.child_cases cj short with lo|hi
    · cases h : b
      · exact Finset.mem_union_right _ (mem lo)
      · exact Finset.mem_union_left _ (mem lo)
    · cases h : b
      · exact Finset.mem_union_left _ (mem hi)
      · exact Finset.mem_union_right _ (mem hi)
  obtain ⟨z,hz,hzc⟩ := cut.inner
  have meet : (T∩half cut.core b).Nonempty :=
    ⟨F z,Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem F hz,mem hzc⟩⟩
  have down := inner.down T cover (F y) (mem target) meet prj
  have neg : -(signedAxis d b)=signedAxis d (!b) := by cases b <;> simp
  rw [neg] at down
  have sub : T⊆half cut.base b := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact mem (Prefix.matches_trans cut.nested (cut.common z hz))
  have yc : cut.core.Matches (y i) := by simpa using Prefix.matches_parent target
  obtain ⟨v,hv,hvc⟩ := cut.outer
  have ins' := (prefixHalves_separated G seed m cut.base b).fill T sub (F y)
    (mem (Prefix.matches_trans cut.nested yc)) down (F v) (mem hvc)
  apply interior_mono (convexHull_mono ?_) ins'
  apply Set.insert_subset
  · exact ⟨v,hv,rfl⟩
  · rw [show (T : Set (Space (d+1)))=F '' (S : Set (BinaryPoint D m)) from Finset.coe_image]
    exact Set.image_mono cut.sub

end
end ConvexHoles
