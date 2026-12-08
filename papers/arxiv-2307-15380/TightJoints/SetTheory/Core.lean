import TightJoints.SetTheory.Redundant

namespace TightJoints.SetTheory
open KKEntropy KKEntropy.Questions KKEntropy.Joints TightJoints.Structural CliquePowers Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {k d : ℕ} {A H : Finset (Finset V)}

/-- Common redundant part of all original r-sets. Connectivity comes from
the equality case of the sharp joint inequality. -/
theorem common_redundant (M : Marking A k d) (hd : 0<d)
    (good : ∀p v,v∈M.mark p → p.val.erase v∈H) {x : ℝ}
    (tight : Tight (projectedConfiguration hd M good) x) :
    ∃ Y : Finset V,Y.card=k ∧ ∀ p : A,p.val\M.mark p=Y := by
  let C := projectedConfiguration hd M good
  have aE : (A.card:ℝ)=realChoose x d := by simpa using tight.points
  have hE : (H.card:ℝ)=realChoose x (d-1) := by simpa using tight.lines
  obtain ⟨_,_,⟨D⟩⟩ := exists_shadow_diagram M hd good tight.range aE hE
  haveI : Nonempty ↥A := Fintype.card_pos_iff.mp tight.points_pos
  let p₀ := Classical.arbitrary ↥A
  let Y := p₀.val\M.mark p₀
  let S := univ.filter fun p : A => p.val\M.mark p=Y
  have sn : S.Nonempty := ⟨p₀,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have all : S=univ := by
    by_contra ne
    obtain ⟨l,hit,miss⟩ := tight.connected hd S sn ne
    obtain ⟨p,hp,lp⟩ := (C.mem_linesOn ..).mp hit
    obtain ⟨q,hq,lq⟩ := (C.mem_linesOn ..).mp miss
    have same := D.shared_redundant hd good p q l
      ((D.deletion p l).mpr ((projected_star M hd good _ _).mp lp))
      ((D.deletion q l).mpr ((projected_star M hd good _ _).mp lq))
    letI : DecidableEq ↥A := Classical.decEq _
    exact (mem_compl.mp hq) (mem_filter.mpr ⟨mem_univ _,same.symm.trans (mem_filter.mp hp).2⟩)
  exact ⟨Y,M.other p₀,fun p => (mem_filter.mp (show p∈S by rw [all]; exact mem_univ p)).2⟩

/-- The complete family obtained after deleting the common redundant part.
The two original families are recovered simultaneously. -/
theorem equality_finite (M : Marking A k d) (hd : 0<d)
    (good : ∀p v,v∈M.mark p → p.val.erase v∈H) {x : ℝ}
    (tight : Tight (projectedConfiguration hd M good) x) :
    ∃ X Y : Finset V,Disjoint X Y ∧ (X.card:ℝ)=x ∧ Y.card=k ∧
      A=(X.powersetCard d).image (fun S => S∪Y) ∧
      H=(X.powersetCard (d-1)).image (fun S => S∪Y) := by
  let C := projectedConfiguration hd M good
  obtain ⟨⟨m,_,rfl⟩,sizes,_⟩ := lemma4_3 tight hd
  have dim : d≤m := Nat.cast_le.mp tight.range
  obtain ⟨Y,ySize,red⟩ := common_redundant M hd good tight
  have covered (p : A) : M.mark p∪Y=p.val := by rw [←red p,union_sdiff_of_subset (M.sub p)]
  have dis (p : A) : Disjoint (M.mark p) Y := by rw [←red p]; exact disjoint_sdiff
  have inj : Function.Injective M.mark := fun p q h => Subtype.ext
    ((covered p).symm.trans ((congrArg (fun S => S∪Y) h).trans (covered q)))
  let F := univ.image M.mark
  have uniform (S : Finset V) (hS : S∈F) : S.card=d := by
    obtain ⟨p,_,rfl⟩ := mem_image.mp hS
    exact M.marked p
  have ct : F.card=m.choose d := by
    rw [card_image_of_injective _ inj,card_univ]
    exact_mod_cast (show (Fintype.card ↥A:ℝ)=(m.choose d:ℝ) by simpa using tight.points)
  have co (S : Finset V) (hS : S∈F) (v : V) (hv : v∈S) :
      m-d+1≤(F.filter (fun B => S.erase v⊆B)).card := by
    obtain ⟨p,_,rfl⟩ := mem_image.mp hS
    let E : H := ⟨p.val.erase v,good _ _ hv⟩
    have sub : (C.linePoints E).image M.mark⊆F.filter (fun B => (M.mark p).erase v⊆B) := by
      intro B hB
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hB
      obtain ⟨w,_,eq⟩ := (projected_star M hd good q E).mp ((C.mem_linePoints ..).mp hq)
      refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ q),fun u hu => ?_⟩
      obtain ⟨uv,up⟩ := mem_erase.mp hu
      have uE : u∈E.val := mem_erase.mpr ⟨uv,M.sub _ up⟩
      have uq : u∈q.val := erase_subset _ _ (eq ▸ uE)
      have either := mem_union.mp (show u∈M.mark q∪Y by rw [covered q]; exact uq)
      exact either.resolve_right (disjoint_left.mp (dis p) up)
    have eq : (C.linePoints E).card=m-d+1 := by
      apply (Nat.cast_inj (R:=ℝ)).mp
      simpa only [Nat.cast_add,Nat.cast_sub dim,Nat.cast_one] using sizes E
    have bound := card_le_card sub
    rwa [card_image_of_injective _ inj,eq] at bound
  obtain ⟨X,xSize,full⟩ := complete_of_uniform_cofaces hd dim uniform ct co
  have sep : Disjoint X Y := by
    apply disjoint_left.mpr
    intro u ux uy
    obtain ⟨S,us,sX,sz⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr ux)
      (by rw [card_singleton]; omega) (xSize ▸ dim)
    have sf : S∈F := full ▸ mem_powersetCard.mpr ⟨sX,sz⟩
    obtain ⟨p,_,rfl⟩ := mem_image.mp sf
    exact disjoint_left.mp (dis p) (us (mem_singleton_self _)) uy
  have add_inj {s : ℕ} : Set.InjOn (fun S : Finset V => S∪Y) (X.powersetCard s : Set (Finset V)) := by
    intro R hr S hs eq
    have dr := sep.mono_left (mem_powersetCard.mp hr).1
    have ds := sep.mono_left (mem_powersetCard.mp hs).1
    exact (union_sdiff_cancel_right dr).symm.trans
      ((congrArg (fun R : Finset V => R\Y) eq).trans (union_sdiff_cancel_right ds))
  refine ⟨X,Y,sep,by rw [xSize],ySize,?_,?_⟩
  · ext S
    constructor
    · intro hs
      let p : A := ⟨S,hs⟩
      exact mem_image.mpr ⟨M.mark p,full ▸ mem_image_of_mem _ (mem_univ p),covered p⟩
    · intro hs
      obtain ⟨T,hT,rfl⟩ := mem_image.mp hs
      rw [←full] at hT
      obtain ⟨p,_,rfl⟩ := mem_image.mp hT
      rw [covered p]; exact p.property
  · apply eq_of_subset_of_card_le
    · intro E hE
      let l : H := ⟨E,hE⟩
      obtain ⟨p,_,lp⟩ := (C.mem_linesOn ..).mp (tight.used hd ▸ mem_univ l)
      obtain ⟨v,hv,eq⟩ := (projected_star M hd good p l).mp lp
      have mp : M.mark p∈X.powersetCard d := full ▸ mem_image_of_mem _ (mem_univ p)
      refine mem_image.mpr ⟨(M.mark p).erase v,mem_powersetCard.mpr
        ⟨(erase_subset ..).trans (mem_powersetCard.mp mp).1,by rw [card_erase_of_mem hv,M.marked]⟩,?_⟩
      have ny := disjoint_left.mp (dis p) hv
      change p.val.erase v=E at eq
      rw [←eq,←covered p]
      ext u
      simp only [mem_union,mem_erase]
      grind
    · rw [card_image_of_injOn add_inj,card_powersetCard,xSize]
      exact_mod_cast (show (m.choose (d-1):ℝ)≤H.card by simpa using tight.lines.ge)

end
end TightJoints.SetTheory
