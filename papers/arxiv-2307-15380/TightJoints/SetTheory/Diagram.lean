import TightJoints.SetTheory.Incidence
import KKEntropy.PartialMain

namespace TightJoints.SetTheory
open KKEntropy KKEntropy.Questions KKEntropy.Joints TightJoints.Structural CliquePowers Finset
open scoped Classical
noncomputable section
variable {V W : Type*} [DecidableEq V] [DecidableEq W] {k d : ℕ} {A H : Finset (Finset V)}

/-- The geometric containment coordinates of a projected partial-shadow
system together with the deletion in its original vertex set. -/
structure ShadowDiagram (M : Marking A k d) (U : Finset W) where
  joint : ↥A ≃ U.powersetCard d
  facet : ↥H ≃ U.powersetCard (d-1)
  deletion : ∀ p E,(facet E).val⊆(joint p).val ↔ ∃v∈M.mark p,p.val.erase v=E.val

theorem projected_star [Fintype V] (M : Marking A k d) (hd : 0<d)
    (good : ∀p v,v∈M.mark p → p.val.erase v∈H) (p : A) (E : H) :
    E∈(projectedConfiguration hd M good).star p ↔ ∃v∈M.mark p,p.val.erase v=E.val := by
  let eqv : Fin d≃M.mark p := (Fintype.equivFinOfCardEq (show Fintype.card ↥(M.mark p)=d by
    simp [M.marked])).symm
  rw [Configuration.mem_star]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨(eqv i).val,(eqv i).property,congrArg Subtype.val hi⟩
  · rintro ⟨v,hv,eq⟩
    obtain ⟨i,hi⟩ := eqv.surjective ⟨v,hv⟩
    refine ⟨i,Subtype.ext ?_⟩
    change p.val.erase (eqv i).val=E.val
    rw [hi]; exact eq

set_option maxHeartbeats 800000 in
theorem exists_shadow_diagram [Fintype V] (M : Marking A k d) (hd : 0<d)
    (good : ∀p v,v∈M.mark p → p.val.erase v∈H) {x : ℝ} (hx : (d:ℝ)≤x)
    (points : (A.card:ℝ)=realChoose x d) (lines : (H.card:ℝ)=realChoose x (d-1)) :
    ∃ U : Finset (Set (Fin d→ℝ)), (U.card:ℝ)=x ∧ Nonempty (ShadowDiagram (H:=H) M U) := by
  let C := projectedConfiguration hd M good
  have tight : Tight C x := ⟨hx,by simpa using points,by simpa using lines⟩
  obtain ⟨U,size,⟨model⟩⟩ := incidence_model tight hd
  exact ⟨U,size,⟨⟨model.joint,model.line,fun p E => (model.incident p E).symm.trans
    (projected_star M hd good p E)⟩⟩⟩

namespace ShadowDiagram
variable {U : Finset W} {M : Marking A k d} (D : ShadowDiagram (H:=H) M U) (hd : 0<d)

/-- In each abstract vertex direction there is a unique deletion of an original
vertex. This is the facet witness attached to the marked joint. -/
theorem exists_deletion (p : A) (z : W) (hz : z∈(D.joint p).val) :
    ∃ v∈M.mark p,∃E : H,p.val.erase v=E.val ∧ (D.facet E).val=(D.joint p).val.erase z := by
  obtain ⟨sub,size⟩ := mem_powersetCard.mp (D.joint p).property
  let B := (D.joint p).val.erase z
  have good : B∈U.powersetCard (d-1) :=
    mem_powersetCard.mpr ⟨(erase_subset ..).trans sub,by simp [B,card_erase_of_mem hz,size]⟩
  obtain ⟨E,hE⟩ := D.facet.surjective ⟨B,good⟩
  have eq : (D.facet E).val=B := congrArg Subtype.val hE
  obtain ⟨v,hv,ev⟩ := (D.deletion p E).mp (eq ▸ (erase_subset ..))
  exact ⟨v,hv,E,ev,eq⟩

include hd in
theorem label_of_deletion (p : A) (v : V) (hv : v∈M.mark p) (good : p.val.erase v∈H) :
    ∃ z∈(D.joint p).val, (D.facet ⟨p.val.erase v,good⟩).val=(D.joint p).val.erase z := by
  let E : H := ⟨p.val.erase v,good⟩
  have size₁ := (mem_powersetCard.mp (D.joint p).property).2
  have size₂ := (mem_powersetCard.mp (D.facet E).property).2
  have sub := (D.deletion p E).mpr ⟨v,hv,rfl⟩
  obtain ⟨z,hz,eq⟩ := erase_rep sub (by omega)
  exact ⟨z,hz,eq.symm⟩

end ShadowDiagram
end
end TightJoints.SetTheory
