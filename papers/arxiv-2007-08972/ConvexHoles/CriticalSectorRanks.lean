import ConvexHoles.CriticalSectorOrder
import ConvexHoles.CriticalFanChart

namespace ConvexHoles.CriticalSector
open Finset Set
open scoped Classical
noncomputable section

variable {A B : Finset (Space 2)} {c : Space 2}
variable (F : FanOrder A B c)

def FanOrder.rank (p : Space 2) := ((A.erase c).filter (fun a=>F.ang a<F.ang p)).card

private theorem cut_count {ι : Type*} [DecidableEq ι] (V : Finset ι) (f : ι→ℝ) {l h : ℝ}
    (lh : l<h) (avoid : ∀a∈V,f a≠l ∧ f a≠h) :
    (V.filter (fun a=>f a<l)).card + (V.filter (fun a=>l≤f a ∧ f a≤h)).card =
      (V.filter (fun a=>f a<h)).card := by
  let L := V.filter (fun a=>f a<l)
  let H := V.filter (fun a=>f a<h)
  have sub : L⊆H := fun a ha=>mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans lh⟩
  have eq : H \ L=V.filter (fun a=>l≤f a ∧ f a≤h) := by
    ext a
    simp only [H,L,Finset.mem_sdiff,mem_filter]
    by_cases m : a∈V
    · have ne := (avoid a m).2
      simp only [m,true_and,not_lt]
      constructor
      · exact fun ⟨hi,lo⟩=>⟨lo,hi.le⟩
      · exact fun ⟨lo,hi⟩=>⟨lt_of_le_of_ne hi ne,lo⟩
    · simp [m]
  rw [←eq,card_sdiff_of_subset sub]
  exact Nat.add_sub_of_le (card_le_card sub)

private theorem wedge_index_gap (gp : GeneralPosition (A∪B)) (ca : c∈A)
    (sep : ∀a∈A,∀b∈B,a 0<b 0) {p q : Space 2} (pb : p∈B) (qb : q∈B)
    (lt : raySlope c p<raySlope c q) :
    wedgeIndex A c q+((A.erase c).filter (·∈planarWedge c p q)).card=wedgeIndex A c p := by
  let R := forwardRays A c
  have pr := sep c ca p pb
  have qr := sep c ca q qb
  have avoid {b} (bb : b∈B) (a) (ar : a∈R) : raySlope c a≠raySlope c b := by
    obtain ⟨aa,fwd⟩ := mem_filter.mp ar
    exact raySlope_ne gp (mem_union_left B ca) (mem_union_left B aa) (mem_union_right A bb)
      fwd.ne (sep c ca b bb).ne (fun e=> (sep a aa b bb).ne (congrArg (fun x : Space 2=>x 0) e))
  have eq : (A.erase c).filter (·∈planarWedge c p q) =
      R.filter (fun a=> -raySlope c q≤ -raySlope c a ∧ -raySlope c a≤ -raySlope c p) := by
    ext a
    constructor
    · intro m
      obtain ⟨am,w⟩ := mem_filter.mp m
      obtain ⟨ac,aa⟩ := mem_erase.mp am
      have fwd : c 0<a 0 := (critical_wedge_forward (LinearEquiv.refl ℝ _) pr qr w).resolve_left ac
      have sides := (wedge_as_slope_interval pr qr fwd lt).mp w
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨aa,fwd⟩,neg_le_neg sides.2,neg_le_neg sides.1⟩
    · intro m
      obtain ⟨ar,lo,hi⟩ := mem_filter.mp m
      obtain ⟨aa,r⟩ := mem_filter.mp ar
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨fun e=>r.ne (congrArg (fun x : Space 2=>x 0) e.symm),aa⟩,?_⟩
      exact (wedge_as_slope_interval pr qr r lt).mpr ⟨neg_le_neg_iff.mp hi,neg_le_neg_iff.mp lo⟩
  rw [eq]
  have cuts := cut_count R (fun a=> -raySlope c a) (neg_lt_neg lt)
    (fun a ar=>⟨fun e=>avoid qb a ar (neg_injective e),fun e=>avoid pb a ar (neg_injective e)⟩)
  have flip (z : Space 2) :
      R.filter (fun a=> -raySlope c a< -raySlope c z)=R.filter (fun a=>raySlope c z<raySlope c a) :=
    filter_congr (fun _ _=>neg_lt_neg_iff)
  rw [flip q,flip p] at cuts
  exact cuts

/-- Moving between two right points crosses the same number of left rays in
the full fan and at the vertical dividing line, in either orientation. -/
theorem FanOrder.rank_gap (gp : GeneralPosition (A∪B)) (ca : c∈A)
    (sep : ∀a∈A,∀b∈B,a 0<b 0) {p q : Space 2} (pb : p∈B) (qb : q∈B) :
    ∃k,(F.rank p+k=F.rank q ∨ F.rank q+k=F.rank p) ∧
      (wedgeIndex A c p+k=wedgeIndex A c q ∨ wedgeIndex A c q+k=wedgeIndex A c p) := by
  have dis : Disjoint A B := Finset.disjoint_left.mpr (fun x xa xb=>(sep x xa x xb).false)
  have bm {b} (bb : b∈B) : b∈(A∪B).erase c := mem_erase.mpr
    ⟨fun eq=>Finset.disjoint_left.mp dis ca (eq ▸ bb),mem_union_right _ bb⟩
  have am {a} (aa : a∈A.erase c) : a∈(A∪B).erase c :=
    mem_erase.mpr ⟨(mem_erase.mp aa).1,mem_union_left _ (mem_erase.mp aa).2⟩
  let k := ((A.erase c).filter (·∈planarWedge c p q)).card
  by_cases eq : p=q
  · exact ⟨0,Or.inl (by simp [eq]),Or.inl (by simp [eq])⟩
  have different : F.ang p≠F.ang q := fun e=>eq (F.inj (bm pb) (bm qb) e)
  have gap {x y} (xb : x∈B) (yb : y∈B) (xy : F.ang x<F.ang y) :
      F.rank x+((A.erase c).filter (·∈planarWedge c x y)).card=F.rank y := by
    have eq : (A.erase c).filter (·∈planarWedge c x y)=
        (A.erase c).filter (fun a=>F.ang x≤F.ang a ∧ F.ang a≤F.ang y) := by
      apply filter_congr
      intro a aa
      exact F.interval x (bm xb) y (bm yb) xy (F.span x xb y yb) a (am aa)
    rw [eq]
    have avoid (b) (bb : b∈B) (a) (aa : a∈A.erase c) : F.ang a≠F.ang b := fun same=>
      Finset.disjoint_left.mp dis (mem_erase.mp aa).2 (F.inj (am aa) (bm bb) same ▸ bb)
    exact cut_count (A.erase c) F.ang xy (fun a aa=>⟨avoid x xb a aa,avoid y yb a aa⟩)
  refine ⟨k,?_,?_⟩
  · rcases lt_or_gt_of_ne different with lt|lt
    · exact .inl (gap pb qb lt)
    · exact .inr (by simpa only [k,wedge_swap c p q] using gap qb pb lt)
  · have distinct := raySlope_ne gp (mem_union_left B ca) (mem_union_right A pb) (mem_union_right A qb)
      (sep c ca p pb).ne (sep c ca q qb).ne eq
    rcases lt_or_gt_of_ne distinct with lt|lt
    · exact .inr (wedge_index_gap gp ca sep pb qb lt)
    · exact .inl (by simpa only [k,wedge_swap c p q] using wedge_index_gap gp ca sep qb pb lt)

end
end ConvexHoles.CriticalSector
