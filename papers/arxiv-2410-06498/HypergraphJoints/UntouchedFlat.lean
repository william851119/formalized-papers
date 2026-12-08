import HypergraphJoints.RankStatements

namespace HypergraphJoints.Pattern
open Finset Function
open scoped Classical
noncomputable section

private def S : Axis.Axes 2 2 := ⟨fun i=>{i},fun _=>singleton_nonempty _,fun _=>by simp⟩
private abbrev pointSpace := Space ℚ 2

/-- The two coordinate lines give one joint at the origin. The additional
line y=1 in the first color is parallel to every line in the second color. -/
private def coloredLine (i : Fin 2) (l : Bool) : AffineSubspace ℚ pointSpace :=
  if i=0 ∧ l=true then Axis.flat {1} (fun _=>1) else coordinateFlat ℚ {i}

private def oneJoint : Configuration ℚ S.pattern Unit (fun _=>Bool) where
  point _ := 0
  point_injective := fun _ _ _=>Subsingleton.elim ..
  flat := coloredLine
  flat_nonempty i l := by
    unfold coloredLine
    split
    · apply AffineSubspace.mk'_nonempty
    · exact ⟨0,(coordinateSpace ℚ {i}).zero_mem⟩
  flat_dimension i l := by
    by_cases chosen : i=0 ∧ l=true
    · rw [coloredLine,if_pos chosen,Axis.finite_dim]
      simp [S,Axis.Axes.pattern]
    · rw [coloredLine,if_neg chosen,Submodule.toAffineSubspace_direction,coordinate_finrank]
      rfl
  joint p := by
    refine ⟨fun _=>false,AffineEquiv.refl ℚ _,rfl,fun e=>?_⟩
    simp [coloredLine,S.edge_eq,S]

private theorem contains_all (x : pointSpace) (h : S.pattern.IsJoint _ coloredLine x) :
    ∃p,oneJoint.point p=x := by
  obtain ⟨T,forms⟩:=h
  let first : S.pattern.Edge := ⟨0,default⟩
  let second : S.pattern.Edge := ⟨1,default⟩
  have far := forms.contains _ _ second
  change x∈coloredLine 1 (T second) at far
  rw [coloredLine,if_neg (fun h=>(by decide : (1 : Fin 2)≠0) h.1)] at far
  have x1 := far 1 (mem_singleton_self _)
  have near := forms.contains _ _ first
  change x∈coloredLine 0 (T first) at near
  unfold coloredLine at near
  split at near
  · have one := Axis.mem_flat.mp near ⟨1,mem_singleton_self _⟩
    change x 1=(1:ℚ) at one
    exact (zero_ne_one (x1.symm.trans one)).elim
  · have x0 := near 0 (mem_singleton_self _)
    exact ⟨(),funext fun j=>by fin_cases j <;> first | exact x0.symm | exact x1.symm⟩

/-- Even a nonempty family consisting of all the actual joints has a flat
where the printed Lemma 4.1 equality fails, already with zero handicap
at degree one. -/
theorem nonempty_untouched_flat :
    ∃(H : Pattern 2 2) (C : Configuration ℚ H Unit (fun _=>Bool)),
    (∀x,H.IsJoint _ C.flat x → ∃p,C.point p=x) ∧
    (∑p,C.rankCount (fun _=>0) (fun _=>0) 1 p 0 true)<(1+H.dim 0).choose (H.dim 0) := by
  refine ⟨S.pattern,oneJoint,contains_all,?_⟩
  apply (oneJoint.empty_site_rank_sum (fun _=>0) (fun _=>0) 1 0 true ?_).2
  intro p h
  change (0 : pointSpace)∈coloredLine 0 true at h
  rw [coloredLine,if_pos ⟨rfl,rfl⟩] at h
  exact zero_ne_one (Axis.mem_flat.mp h ⟨1,mem_singleton_self _⟩)

end
end HypergraphJoints.Pattern
