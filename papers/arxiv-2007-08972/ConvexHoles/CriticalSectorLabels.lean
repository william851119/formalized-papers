import ConvexHoles.CriticalSectorRanks
import ConvexHoles.SortedWedgeIndices

namespace ConvexHoles.CriticalSector
open Finset
open scoped Classical
noncomputable section
variable {A B : Finset (Space 2)} {c : Space 2}

structure FanLabel (F : FanOrder A B c) where
  point : Fin (A.erase c).card ≃ ↥(A.erase c)
  mono : StrictMono (fun i=>F.ang (point i).val)

theorem fan_label (F : FanOrder A B c) : Nonempty (FanLabel F) := by
  obtain ⟨e,h⟩ := sorted_labeling (A.erase c) F.ang (F.inj.mono (by
    intro p m
    exact mem_erase.mpr ⟨(mem_erase.mp m).1,mem_union_left _ (mem_erase.mp m).2⟩)) rfl
  exact ⟨⟨e,h⟩⟩

namespace FanLabel
variable {F : FanOrder A B c} (G : FanLabel F)
def ray (i : Fin (A.erase c).card) : Space 2 := (G.point i).val

theorem ray_mem (i) : G.ray i∈A.erase c := (G.point i).property
theorem ray_config (i) : G.ray i∈(A∪B).erase c :=
  mem_erase.mpr ⟨(mem_erase.mp (G.ray_mem i)).1,mem_union_left _ (mem_erase.mp (G.ray_mem i)).2⟩

theorem first_ray (i) : G.ray i=F.u ↔ i.val=0 := by
  let j := G.point.symm ⟨F.u,F.u_mem⟩
  have val : G.ray j=F.u := congrArg Subtype.val (G.point.apply_symm_apply _)
  have zero : j.val=0 := by
    by_contra! bad
    let z : Fin (A.erase c).card := ⟨0,by have := j.isLt; omega⟩
    have less := G.mono (show z<j from Nat.pos_of_ne_zero bad)
    change F.ang (G.ray z)<F.ang (G.ray j) at less
    rw [val,F.first] at less
    exact less.not_ge (F.bounds _ (G.ray_config z)).1
  have unique : Function.Injective G.ray := fun _ _ e=>G.point.injective (Subtype.ext e)
  exact ⟨fun e=>by rw [unique (e.trans val.symm),zero],fun e=>(Fin.ext (e.trans zero.symm) : i=j) ▸ val⟩

theorem last_ray (i) : G.ray i=F.v ↔ i.val+1=(A.erase c).card := by
  let j := G.point.symm ⟨F.v,F.v_mem⟩
  have val : G.ray j=F.v := congrArg Subtype.val (G.point.apply_symm_apply _)
  have last : j.val+1=(A.erase c).card := by
    by_contra! bad
    let z : Fin (A.erase c).card := ⟨j.val+1,by have := j.isLt; omega⟩
    have less := G.mono (show j<z from Nat.lt_succ_self _)
    change F.ang (G.ray j)<F.ang (G.ray z) at less
    rw [val,F.last] at less
    exact less.not_ge (F.bounds _ (G.ray_config z)).2
  have unique : Function.Injective G.ray := fun _ _ e=>G.point.injective (Subtype.ext e)
  exact ⟨fun e=>by rw [unique (e.trans val.symm),last],fun e=>(Fin.ext (by omega) : i=j) ▸ val⟩

theorem short {l h : Fin (A.erase c).card} (lh : l<h)
    (proper : 0<l.val ∨ h.val+1<(A.erase c).card) : F.ang (G.ray h)<F.ang (G.ray l)+2 := by
  rcases proper with away|away
  · have m := F.middle _ (G.ray_mem l) (fun eq=>by have := (G.first_ray l).mp eq; omega)
        (fun eq=>by have := (G.last_ray l).mp eq; have := h.isLt; change l.val<h.val at lh; omega)
    linarith only [m.1,(F.bounds _ (G.ray_config h)).2]
  · have m := F.middle _ (G.ray_mem h)
        (fun eq=>by have := (G.first_ray h).mp eq; change l.val<h.val at lh; omega)
        (fun eq=>by have := (G.last_ray h).mp eq; omega)
    linarith only [m.2,(F.bounds _ (G.ray_config l)).1]

theorem rank_ray (i) : F.rank (G.ray i)=i.val := by
  let emb := G.point.toEmbedding.trans (Function.Embedding.subtype _)
  have eq : (A.erase c).filter (fun a=>F.ang a<F.ang (G.ray i))=(Iio i).map emb := by
    ext a
    constructor
    · intro m
      obtain ⟨aa,lt⟩ := mem_filter.mp m
      let j := G.point.symm ⟨a,aa⟩
      have val : G.ray j=a := congrArg Subtype.val (G.point.apply_symm_apply _)
      exact mem_map.mpr ⟨j,mem_Iio.mpr (G.mono.lt_iff_lt.mp (show F.ang (G.ray j)<F.ang (G.ray i) by rwa [val])),val⟩
    · rintro m
      obtain ⟨j,ji,rfl⟩ := mem_map.mp m
      exact mem_filter.mpr ⟨G.ray_mem j,G.mono (mem_Iio.mp ji)⟩
  rw [FanOrder.rank,eq,card_map,Fin.card_Iio]

theorem ray_lt (i) (x : Space 2) : F.ang (G.ray i)<F.ang x ↔ i.val<F.rank x := by
  let S (p : Space 2) := (A.erase c).filter (fun a=>F.ang a<F.ang p)
  have card : (S (G.ray i)).card=i.val := G.rank_ray i
  change _ ↔ i.val<(S x).card
  rw [←card]
  constructor
  · intro lt
    have sub : S (G.ray i)⊆S x := fun a ha=>mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans lt⟩
    apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩)
    intro eq
    have m : G.ray i∈S x := mem_filter.mpr ⟨G.ray_mem i,lt⟩
    have false_ : G.ray i∈S (G.ray i) := eq ▸ m
    exact (lt_irrefl _) (mem_filter.mp false_).2
  · intro less
    by_contra! le
    exact less.not_ge (card_le_card (show S x⊆S (G.ray i) from fun a ha=>
      mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans_le le⟩))

theorem off_right (ca : c∈A) (dis : Disjoint A B) (i) {p} (pb : p∈B) :
    F.ang (G.ray i)≠F.ang p := by
  have pc : p≠c := fun eq=>Finset.disjoint_left.mp dis ca (eq ▸ pb)
  have pm : p∈(A∪B).erase c := mem_erase.mpr ⟨pc,mem_union_right A pb⟩
  intro eq
  exact Finset.disjoint_left.mp dis (mem_erase.mp (G.ray_mem i)).2 (F.inj (G.ray_config i) pm eq ▸ pb)

theorem right_iff (ca : c∈A) (dis : Disjoint A B) {l h : Fin (A.erase c).card} (lh : l<h)
    (proper : 0<l.val ∨ h.val+1<(A.erase c).card) {p} (pb : p∈B) :
    p∈planarWedge c (G.ray l) (G.ray h) ↔ l.val<F.rank p ∧ F.rank p≤h.val := by
  have pm : p∈(A∪B).erase c := mem_erase.mpr ⟨fun eq=>Finset.disjoint_left.mp dis ca (eq ▸ pb),mem_union_right A pb⟩
  rw [F.interval _ (G.ray_config l) _ (G.ray_config h) (G.mono lh) (G.short lh proper) _ pm]
  have lower : F.ang (G.ray l)≤F.ang p ↔ l.val<F.rank p := by
    rw [←G.ray_lt l]
    exact ⟨fun le=>lt_of_le_of_ne le (G.off_right ca dis l pb),le_of_lt⟩
  have upper : F.ang p≤F.ang (G.ray h) ↔ F.rank p≤h.val := by
    simpa only [not_lt] using not_congr (G.ray_lt h p)
  exact and_congr lower upper

include G in
theorem rank_bounds (ca : c∈A) (dis : Disjoint A B) {p} (pb : p∈B) :
    0<F.rank p ∧ F.rank p<(A.erase c).card := by
  have pm : p∈(A∪B).erase c := mem_erase.mpr ⟨fun eq=>Finset.disjoint_left.mp dis ca (eq ▸ pb),mem_union_right A pb⟩
  let u := G.point.symm ⟨F.u,F.u_mem⟩
  let v := G.point.symm ⟨F.v,F.v_mem⟩
  have eu : G.ray u=F.u := congrArg Subtype.val (G.point.apply_symm_apply _)
  have ev : G.ray v=F.v := congrArg Subtype.val (G.point.apply_symm_apply _)
  have un := (G.first_ray u).mp eu
  have vn := (G.last_ray v).mp ev
  have before : F.ang (G.ray u)<F.ang p := lt_of_le_of_ne (by rw [eu,F.first]; exact (F.bounds _ pm).1) (G.off_right ca dis u pb)
  have after : F.ang p≤F.ang (G.ray v) := by rw [ev,F.last]; exact (F.bounds _ pm).2
  have lo := (G.ray_lt u p).mp before
  have hi : ¬v.val<F.rank p := fun h=>after.not_gt ((G.ray_lt v p).mpr h)
  omega

end FanLabel
end
end ConvexHoles.CriticalSector
