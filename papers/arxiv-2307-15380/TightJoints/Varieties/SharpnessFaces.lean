import TightJoints.PackingArrangement
import TightJoints.SetTheory.Hyperplanes
import TightJoints.OrderedEdges

namespace TightJoints.Extremizer
open SetTheory Projected Varieties Curves Polynomial Module Finset
open scoped Classical Polynomial
noncomputable section
variable {r : ℕ} {k m : Fin r→ℕ} {V K : Type*} [Fintype V] [Field K]
    {t : V ↪ K} (N : Nodes t (dimension k m)) (hd : 0<dimension k m)
    (hk : ∀ i,k i≤dimension k m) {T : Finset V}

omit [Fintype V] in
private theorem monic_eval_injective {d : ℕ} (N : Fin d ↪ K) (hd : 0<d)
    {p q : K[X]} (pm : p.Monic) (qm : q.Monic) (pd : p.natDegree=d)
    (qd : q.natDegree=d) (values : ∀i,p.eval (N i)=q.eval (N i)) : p=q := by
  let a := monicEquivDegreeLT d ⟨p,pm,pd⟩
  let b := monicEquivDegreeLT d ⟨q,qm,qd⟩
  have form₁ : X^d+a.val=p := congrArg Subtype.val ((monicEquivDegreeLT d).symm_apply_apply _)
  have form₂ : X^d+b.val=q := congrArg Subtype.val ((monicEquivDegreeLT d).symm_apply_apply _)
  have sm (u : degreeLT K d) : u.val.natDegree<d := by
    by_cases z : u.val=0
    · simpa [z] using hd
    exact (natDegree_lt_iff_degree_lt z).mpr (mem_degreeLT.mp u.property)
  have same : a.val=b.val := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ N.injective
    · intro i
      have h := values i
      rw [←form₁,←form₂,eval_add,eval_add] at h
      exact add_left_cancel h
    · simp [sm]
  rw [←form₁,←form₂,same]

theorem incident_face_subset (size : T.card=dimension k m) (l : Label (V:=V) k m)
    (atPoint : (variety N hd hk l).On (point N T)) : l.2.1.val⊆T := by
  have h : point N T ∈ vertexFlat (r:=dimension k m) N l.2.1.val :=
    (Coordinate.flatVariety_on ..).mp atPoint
  have sz := (mem_powersetCard.mp l.2.1.property).2
  obtain ⟨g,gm,gd,van,vals⟩ := (projection_of_intersection N l.2.1.val (by omega) _).mp h
  have eq : vertex t T=g := monic_eval_injective N.node hd (monic_vertex ..) gm
    ((degree_vertex ..).trans size) gd (fun j => congrFun vals j)
  intro v hv
  exact (zero_vertex ..).mp (eq ▸ van v hv)

theorem hyperplane_obstruction (v : V) (e : Finset (Label (V:=V) k m))
    (uses : ∀l∈e,v∈l.2.1.val) : ¬IsJoint (variety N hd hk) (point N T) e := by
  rintro ⟨b,ok⟩
  let D := vertexFlat (r:=dimension k m) N {v}
  have inside (j) : b j∈D.direction := by
    obtain ⟨l,i⟩ := j
    obtain ⟨on,_,h⟩ := ok l
    have tang : (variety N hd hk l.val).tangent (point N T)=
        (vertexFlat (r:=dimension k m) N l.val.2.1.val).direction :=
      Coordinate.flatVariety_tangent _ _ _ _ on
    have sub : vertexFlat (r:=dimension k m) N l.val.2.1.val≤D := by
      intro y hy
      have sz := (mem_powersetCard.mp l.val.2.1.property).2
      obtain ⟨g,gm,gd,van,vals⟩ := (projection_of_intersection N l.val.2.1.val (by omega) _).mp hy
      apply (projection_of_intersection N {v} (by rw [card_singleton]; omega) _).mpr
      exact ⟨g,gm,gd,fun w hw=>(mem_singleton.mp hw) ▸ van v (uses _ l.prop),vals⟩
    exact AffineSubspace.direction_le sub (tang ▸ h i)
  have full : D.direction=⊤ := top_unique (b.span_eq ▸ Submodule.span_le.mpr (by
    rintro _ ⟨j,rfl⟩; exact inside j))
  have sz := flat_dimension (r:=dimension k m) N {v} hd (Nat.sub_le ..)
  have same := congrArg (fun U : Submodule K (Point (dimension k m) K) => finrank K U) full
  change finrank K D.direction = finrank K (⊤ : Submodule K (Point (dimension k m) K)) at same
  simp only [finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at same
  change finrank K D.direction=dimension k m-({v}:Finset V).card at sz
  rw [card_singleton,same] at sz
  omega

end
end TightJoints.Extremizer
