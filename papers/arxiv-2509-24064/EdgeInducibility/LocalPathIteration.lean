import EdgeInducibility.LocalPathBase
import EdgeInducibility.LocalPathCounting

namespace EdgeInducibility.LocalGraph.PathHost
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

private def External (A : LocalGraph (Host k)) := ∀x y i j,part x≠part y →
    A.mult (x,i) (y,j)=(skeleton k).mult (part x,i) (part y,j)

private theorem base_external : External (baseGraph k) := fun _ _ _ _ _=>rfl
private theorem inserted_external (H : LocalGraph (Fin k)) (σ : Host k→Bool ≃ Bool) :
    External (enlarge H σ) := by intro x y i j h; simp [enlarge,substitute,h]

private theorem wedge_parts {A : LocalGraph (Host k)} (ext : External A) {c u v}
    (w : A.Wedge c u v) : (part c=part u ∧ part c=part v) ∨
      (part c≠part u ∧ part c≠part v ∧ part u≠part v) := by
  obtain ⟨i,neg⟩ := w.negative
  obtain ⟨j,pos⟩ := w.positive
  have p := pos true j
  have n := neg false i
  simp only [eq_self,and_self,if_true] at p n
  by_cases h : part c=part u
  · left
    refine ⟨h,?_⟩
    by_contra neq
    have h' : part u≠part v := h ▸ neq
    have zero := w.missing true j
    rw [ext _ _ _ _ neq,h] at p
    rw [ext _ _ _ _ h'] at zero
    omega
  · right
    by_cases eq : part c=part v
    · have h' : part v≠part u := eq ▸ h
      have zero := w.missing.reverse false i
      rw [ext _ _ _ _ h,eq] at n
      rw [ext _ _ _ _ h'] at zero
      omega
    · refine ⟨h,eq,?_⟩
      intro same
      have zero := pos false i
      simp only [Bool.false_eq_true,false_and,if_false] at zero
      rw [ext _ _ _ _ h,same] at n
      rw [ext _ _ _ _ eq] at zero
      omega

private theorem transfer_wedge {A B : LocalGraph (Host k)} (p : External A) (q : External B)
    {c u v} (w : A.Wedge c u v) (diff : part c≠part u ∧ part c≠part v ∧ part u≠part v) :
    B.Wedge c u v := by
  obtain ⟨i,neg⟩ := w.negative
  obtain ⟨j,pos⟩ := w.positive
  exact ⟨⟨i,fun a b=>(q _ _ _ _ diff.1).trans ((p _ _ _ _ diff.1).symm.trans (neg a b))⟩,
    ⟨j,fun a b=>(q _ _ _ _ diff.2.1).trans ((p _ _ _ _ diff.2.1).symm.trans (pos a b))⟩,
    fun a b=>(q _ _ _ _ diff.2.2).trans ((p _ _ _ _ diff.2.2).symm.trans (w.missing a b))⟩

private theorem base_distinct {c u v : Host k} (w : (baseGraph k).Wedge c u v) :
    part c≠part u ∧ part c≠part v ∧ part u≠part v := by
  apply (wedge_parts base_external w).resolve_left
  rintro ⟨same,_⟩
  obtain ⟨i,neg⟩ := w.negative
  have h := neg false i
  change (skeleton k).mult (part c,false) (part u,i)=_ at h
  rw [same,(skeleton k).loopless] at h
  simp at h

private theorem split_copy (H : LocalGraph (Fin k)) (σ : Host k→Bool ≃ Bool) {S}
    (h : S∈copySets pathThree (enlarge H σ)) :
    S∈copySets pathThree (baseGraph k) ∨ ∃ b T,T∈copySets pathThree H ∧ S=T.map (branch b) := by
  obtain ⟨c,u,v,eq,w⟩ := wedge_of_copy h
  rcases wedge_parts (inserted_external H σ) w with ⟨cu,cv⟩|diff
  · right
    have allPart (z) (hz : z∈S) : part z=part c := by
      rw [eq] at hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl <;> tauto
    rcases c with ⟨i,b⟩|⟨b,i⟩
    · obtain ⟨_,neg⟩ := w.negative
      apply (neg.ne ?_).elim
      cases u with
      | inl z => exact congrArg Sum.inl (Sum.inl.inj cu)
      | inr z => cases cu
    · have form (z) (hz : z∈S) : late b (index z)=z := by
        obtain hz' := allPart z hz
        rcases z with ⟨j,p⟩|⟨p,j⟩
        · cases hz'
        · have pb : p=b := Sum.inr.inj hz'
          subst p
          rfl
      have back : S=(S.image index).map (branch b) := by
        ext z
        constructor
        · intro m
          exact mem_map.mpr ⟨index z,mem_image_of_mem _ m,form z m⟩
        · intro m
          obtain ⟨j,hj,rfl⟩ := mem_map.mp m
          obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
          change late b (index x)∈S
          rwa [form _ hx]
      exact ⟨b,S.image index,(branch_iff H σ _ _).mp (back ▸ h),back⟩
  · left
    have other := (transfer_wedge (inserted_external H σ) base_external w diff).copy
    rwa [←eq] at other

/-- Precisely the old paths and the internal paths in each of the two late
classes survive. Two vertices from one late class and a vertex outside it
cannot form an induced locally directed path. -/
theorem exact_enlarge (H : LocalGraph (Fin k)) (σ : Host k→Bool ≃ Bool) :
    copies pathThree (enlarge H σ)=copies pathThree (baseGraph k)+2*copies pathThree H := by
  have keep (a : copySets pathThree (baseGraph k)) : a.val∈copySets pathThree (enlarge H σ) := by
    obtain ⟨c,u,v,eq,w⟩ := wedge_of_copy a.prop
    have other := (transfer_wedge base_external (inserted_external H σ) w (base_distinct w)).copy
    rwa [←eq] at other
  let f : ↥(copySets pathThree (baseGraph k)) ⊕ (Bool × copySets pathThree H) →
      copySets pathThree (enlarge H σ) := Sum.elim
    (fun x=>⟨x.val,keep x⟩) (fun ⟨b,T⟩=>⟨T.val.map (branch b),(branch_iff H σ _ _).mpr T.prop⟩)
  have separate (A : copySets pathThree (baseGraph k)) (b : Bool) (T : Finset (Fin k)) :
      A.val≠T.map (branch b) := by
    obtain ⟨c,u,v,e,w⟩ := wedge_of_copy A.prop
    intro eq
    have pc (x) (m : x∈A.val) : part x=Sum.inr b := by
      rw [eq] at m
      obtain ⟨i,_,rfl⟩ := mem_map.mp m
      rfl
    apply (base_distinct w).1
    exact (pc c (by rw [e]; simp)).trans (pc u (by rw [e]; simp)).symm
  have bij : Function.Bijective f := by
    constructor
    · rintro (a|⟨p,S⟩) (b|⟨q,T⟩) eq <;> have e := congrArg Subtype.val eq
      · exact congrArg Sum.inl (Subtype.ext e)
      · exact (separate _ _ _ e).elim
      · exact (separate _ _ _ e.symm).elim
      · have tags := disjoint_branches H _ _ _ _ e
        exact congrArg Sum.inr (Prod.ext tags.1 tags.2)
    · rintro ⟨S,hS⟩
      rcases split_copy H σ hS with a|⟨b,T,h,eq⟩
      · exact ⟨.inl ⟨S,a⟩,rfl⟩
      · exact ⟨.inr (b,⟨T,h⟩),Subtype.ext eq.symm⟩
  simpa only [copies,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] using
    (Fintype.card_congr (Equiv.ofBijective f bij)).symm
end
end EdgeInducibility.LocalGraph.PathHost
