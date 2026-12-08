import TightJoints.SetTheory.Diagram

namespace TightJoints.SetTheory
open KKEntropy KKEntropy.Questions Finset
open scoped Classical
noncomputable section
variable {V W : Type*} [DecidableEq V] [DecidableEq W] {k d : ℕ}
    {A H : Finset (Finset V)} {U : Finset W} {M : Marking A k d}

private theorem diamond {B R : Finset V} {v w a b : V} (vw : v≠w) (vB : v∉B) (wB : w∉B)
    (av : a≠v) (bw : b≠w) (size : R.card=B.card+1)
    (left : (insert v B).erase a⊆R) (right : (insert w B).erase b⊆R) : a=b := by
  by_contra ab
  have sub : insert v (insert w B)⊆R := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact left (mem_erase.mpr ⟨Ne.symm av,mem_insert_self ..⟩)
    rcases mem_insert.mp hx with rfl|hx
    · exact right (mem_erase.mpr ⟨Ne.symm bw,mem_insert_self ..⟩)
    by_cases e : x=a
    · subst x; exact right (mem_erase.mpr ⟨ab,mem_insert_of_mem hx⟩)
    · exact left (mem_erase.mpr ⟨e,mem_insert_of_mem hx⟩)
  have le := card_le_card sub
  rw [card_insert_of_notMem (by simp [vw,vB]),card_insert_of_notMem wB,size] at le
  omega

namespace ShadowDiagram
variable (D : ShadowDiagram (H:=H) M U) (hd : 0<d)
    (good : ∀p v,v∈M.mark p → p.val.erase v∈H)

include hd good in
/-- A third joint in the complete abstract arrangement forces the marked
deletions in the two adjacent original sets to match off their common facet. -/
theorem marked_on_shared (p q : A) (E : H) (fp : (D.facet E).val⊆(D.joint p).val)
    (fq : (D.facet E).val⊆(D.joint q).val) {a : V} (aE : a∈E.val) (pa : a∈M.mark p) :
    a∈M.mark q := by
  by_cases pq : p=q
  · simpa [pq] using pa
  obtain ⟨v,hv,hp⟩ := (D.deletion p E).mp fp
  obtain ⟨w,hw,hq⟩ := (D.deletion q E).mp fq
  have vp := M.sub p hv
  have wq := M.sub q hw
  have vp' : insert v E.val=p.val := hp ▸ insert_erase vp
  have wq' : insert w E.val=q.val := hq ▸ insert_erase wq
  have vw : v≠w := fun vw => pq (Subtype.ext (vp'.symm.trans ((congrArg (fun x => insert x E.val) vw).trans wq')))
  have vE : v∉E.val := hp ▸ notMem_erase _ _
  have wE : w∉E.val := hq ▸ notMem_erase _ _
  have av : a≠v := fun eq => vE (eq ▸ aE)
  obtain ⟨x,xp,xe⟩ := D.label_of_deletion hd p v hv (good p v hv)
  obtain ⟨y,yq,ye⟩ := D.label_of_deletion hd q w hw (good q w hw)
  have he₁ : (⟨p.val.erase v,good p v hv⟩ : H)=E := Subtype.ext hp
  have he₂ : (⟨q.val.erase w,good q w hw⟩ : H)=E := Subtype.ext hq
  rw [he₁] at xe
  rw [he₂] at ye
  let B := (D.facet E).val
  have pp : insert x B=(D.joint p).val := by unfold B; rw [xe,insert_erase xp]
  have qq : insert y B=(D.joint q).val := by unfold B; rw [ye,insert_erase yq]
  have xB : x∉B := by unfold B; rw [xe]; exact notMem_erase _ _
  have yB : y∉B := by unfold B; rw [ye]; exact notMem_erase _ _
  have xy : x≠y := fun h => pq (D.joint.injective (Subtype.ext (pp.symm.trans
    ((congrArg (fun t => insert t B) h).trans qq))))
  let F : H := ⟨p.val.erase a,good _ _ pa⟩
  obtain ⟨z,zp,zf⟩ := D.label_of_deletion hd p a pa F.property
  change (D.facet F).val=(D.joint p).val.erase z at zf
  have zx : z≠x := by
    intro eq
    have fe := D.facet.injective (Subtype.ext (zf.trans (eq ▸ xe.symm)))
    have rev : p.val.erase a=p.val.erase v := (congrArg Subtype.val fe).trans hp.symm
    exact av (p.val.erase_injOn (M.sub p pa) vp rev)
  have zB : z∈B := by unfold B; rw [xe]; exact mem_erase.mpr ⟨zx,zp⟩
  have zq : z∈(D.joint q).val := fq zB
  obtain ⟨b,hb,G,gb,zg⟩ := D.exists_deletion q z zq
  have bw : b≠w := by
    intro eq
    have ge : G=E := Subtype.ext (gb.symm.trans (eq ▸ hq))
    rw [ge,ye] at zg
    have yz := (D.joint q).val.erase_injOn yq zq zg
    exact yB (yz.symm ▸ zB)
  let R := (insert x (insert y B)).erase z
  have Rmem : R∈U.powersetCard d := by
    have fsub := (mem_powersetCard.mp (D.facet E).property).1
    have psub := (mem_powersetCard.mp (D.joint p).property).1
    have qsub := (mem_powersetCard.mp (D.joint q).property).1
    have bc := (mem_powersetCard.mp (D.facet E).property).2
    refine mem_powersetCard.mpr ⟨(erase_subset ..).trans (insert_subset (psub xp) (insert_subset (qsub yq) fsub)),?_⟩
    dsimp only [R]
    rw [card_erase_of_mem (mem_insert_of_mem (mem_insert_of_mem zB)),
      card_insert_of_notMem (by simp [xy,xB]),card_insert_of_notMem yB]
    change B.card=d-1 at bc
    omega
  obtain ⟨s,hs⟩ := D.joint.surjective ⟨R,Rmem⟩
  have sr : (D.joint s).val=R := congrArg Subtype.val hs
  have fs : (D.facet F).val⊆(D.joint s).val := by
    rw [zf,←pp,sr]
    exact erase_subset_erase _ (insert_subset_insert _ (subset_insert _ _))
  have gs : (D.facet G).val⊆(D.joint s).val := by
    rw [zg,←qq,sr]
    exact erase_subset_erase _ (subset_insert _ _)
  obtain ⟨_,_,sf⟩ := (D.deletion s F).mp fs
  obtain ⟨_,_,sg⟩ := (D.deletion s G).mp gs
  have len (t : A) : t.val.card=k+d := by
    have h := card_sdiff_add_card_eq_card (M.sub t)
    simpa [M.other,M.marked] using h.symm
  have eSize : E.val.card=k+d-1 := by rw [←hp,card_erase_of_mem vp,len]
  have ab := diamond (R:=s.val) vw vE wE av bw (by rw [len,eSize]; omega)
    (by rw [vp']; change F.val⊆s.val; rw [←sf]; exact erase_subset ..) (by rw [wq',gb,←sg]; exact erase_subset ..)
  simpa [ab] using hb

include hd good in
theorem shared_redundant (p q : A) (E : H) (fp : (D.facet E).val⊆(D.joint p).val)
    (fq : (D.facet E).val⊆(D.joint q).val) : p.val\M.mark p=q.val\M.mark q := by
  have dir (x y : A) (fx : (D.facet E).val⊆(D.joint x).val) (fy : (D.facet E).val⊆(D.joint y).val) :
      x.val\M.mark x⊆y.val\M.mark y := by
    intro a ha
    obtain ⟨hx,nx⟩ := mem_sdiff.mp ha
    obtain ⟨v,hv,xe⟩ := (D.deletion x E).mp fx
    obtain ⟨w,hw,ye⟩ := (D.deletion y E).mp fy
    have he : a∈E.val := xe ▸ mem_erase.mpr ⟨fun h => nx (h ▸ hv),hx⟩
    refine mem_sdiff.mpr ⟨erase_subset w y.val (ye ▸ he),?_⟩
    exact fun mark => nx (D.marked_on_shared hd good y x E fy fx he mark)
  exact Subset.antisymm (dir p q fp fq) (dir q p fq fp)

end ShadowDiagram
end
end TightJoints.SetTheory
