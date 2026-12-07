import ConvexHoles.HexagonBlockFromFan
import ConvexHoles.HexagonTrial

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical Fin.NatCast
noncomputable section

/-- Cardinality of a five-run avoiding the one unmatched outer vertex.
The only vertices left in its sectors are their private representatives. -/
private theorem clean_run_count {b : ℕ} [NeZero b] (A : Finset Pt) (S : Fin b → Finset Pt)
    (av : ∀j,S j⊆A) (f : Fin b ↪ Pt) (exclusive : ∀i j,i≠j → f i∉S j) {z : Pt}
    (remain : A \ univ.image f={z}) (i : Fin b) (clean : ∀t : ℕ,t<5 → z∉S (i+(t:Fin b))) :
    (sectorRun S i 5).card≤5 := by
  let g (t : Fin 5) := f (i+(t.val:Fin b))
  have sub : sectorRun S i 5 ⊆ univ.image g := by
    intro x hx
    obtain ⟨t,ts,xt⟩ := mem_biUnion.mp hx
    have small := mem_range.mp ts
    have xA := av _ xt
    have xF : x∈univ.image f := by
      by_contra no
      have eq : x=z := mem_singleton.mp (remain ▸ mem_sdiff.mpr ⟨xA,no⟩)
      exact clean t small (eq ▸ xt)
    obtain ⟨j,_,rfl⟩ := mem_image.mp xF
    have where_ : j=i+(t:Fin b) := by by_contra wrong; exact exclusive j _ wrong xt
    exact mem_image.mpr ⟨⟨t,small⟩,mem_univ _,congrArg f where_.symm⟩
  exact (card_le_card sub).trans (by simpa using card_image_le (s:=univ) (f:=g))

/-- The full-occupancy, recentering and convex replacement endgame of
Valtr §2.3. The only sector-count input is the multiple-sector estimate
at all fourth-layer centers of this specific minimum shell. -/
theorem impossible_shell {V W : Finset Pt} (gp : GeneralPosition V) (island : IsIsland V W)
    (order : (layer W).card=181)
    (minimal : ∀Z⊆V,Z.card=(layer W).card → ConvexPosition Z →
      (Valtr.extra V (layer W)).card≤(Valtr.extra V Z).card)
    (noHex : ∀H : Finset Pt,H.card=6 → ¬IsHole V H)
    {b c : ℕ} [NeZero b] [NeZero c] {B : Fin b ↪ Pt} {C : Fin c ↪ Pt} {d : Pt}
    (h : LayeredFan V (core W) B C d)
    (run : ∀x∈core (core (core W)),RunBound V (layer W) (core W) B x) : False := by
  let U := core W
  let A := layer W
  have av : A⊆V := (filter_subset ..).trans island.1
  have non : A.Nonempty := card_pos.mp (by rw [show A=layer W from rfl,order]; decide)
  have dis : Disjoint A U := Finset.disjoint_left.mpr fun _ ha hu => (mem_sdiff.mp hu).2 ha
  have bound (T : Finset Pt) (tc : T⊆U) (some_ : T.Nonempty) (cv : ConvexPosition T) : T.card<A.card :=
    inner_layer_smaller island non minimal tc some_ cv
  have bcount : (layer U).card=b := by rw [←h.bi,card_image_of_injective _ B.injective]; simp
  have bc : b<A.card := bcount ▸ bound (layer U) (filter_subset ..) ⟨B 0,h.outer _⟩ (layer_convex U)
  have cc : (layer (core U)).card<A.card := bound _ ((filter_subset ..).trans sdiff_subset) ⟨C 0,h.inner _⟩ (layer_convex _)
  have R₀ := run d h.dc
  have occ := h.all_occupied noHex av dis bc R₀
  obtain ⟨exactCount,f,own,exclusive,z,za,remain⟩ := h.representative_count noHex av dis bc R₀
  have small : (layer (core U)).card≤b := by omega
  have big : 15≤b := by change (layer W).card=b+1 at exactCount; omega
  have room : 6≤b := by omega
  have inside : (U:Set Pt)⊆convexHull ℝ (A:Set Pt) := by
    rw [show A=layer W from rfl,layer_hull]; exact fun x hx => subset_convexHull ℝ _ (mem_sdiff.mp hx).1
  let S := outerSector V A U B d
  have sA (i) : S i⊆A := by intro x hx; rw [←h.cover noHex av dis]; exact mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
  let T := univ.filter (fun i => z∈S i)
  have rare : T.card≤2 := h.unmatched_at_most_two av dis inside (layer_convex W)
    (by change 3≤(layer W).card; omega) occ f own exclusive za remain
  obtain ⟨i,clean⟩ := five_away big T rare
  have clean' (t : ℕ) (k : t<5) : z∉S (i+(t:Fin b)) := fun mem => clean t k (mem_filter.mpr ⟨mem_univ _,mem⟩)
  have size := clean_run_count A S sA f exclusive remain i clean'
  let R := A \ sectorRun S i 5
  have rA : R⊆A := sdiff_subset
  have rU : Disjoint R U := dis.mono_left rA
  obtain ⟨d',depth,firstCenter⟩ := h.exists_window_center room occ small i noHex
  let h' : LayeredFan V U B C d' := ⟨h.gp,h.island,h.bs,h.cs,h.bi,h.ci,h.bt,h.ct,depth⟩
  have occ' := h'.all_occupied noHex av dis bc (run d' depth)
  have same := h.recenter h' occ occ' small
  have pEq : h.pentagon room occ i=h'.pentagon room occ' i := by
    apply Function.Embedding.ext
    intro j
    exact congrFun same _
  have center : d'∈convexHull ℝ (Set.range (h'.pentagon room occ' i)) := pEq ▸ firstCenter
  let F := h'.block room occ' small i center
  have sectorEq (j : Fin b) : outerSector V A U B d' j=S j := by
    change outerSector V A U B d' j=outerSector V A U B d j
    have op : fanApex V U B d j=some (apexAt V U B d j) := apexAt_some (occ j)
    have op' : fanApex V U B d' j=some (apexAt V U B d' j) := apexAt_some (occ' j)
    have eq : apexAt V U B d j=apexAt V U B d' j := congrFun same j
    simp only [outerSector,op,op',eq]
  have abs_ (x) (xm : x∈R) (j : Fin 5) : ¬F.aperture j x := by
    intro yes
    have mem := (h'.block_aperture (small:=small) (cen:=center) (rA xm) j).mp yes
    rw [sectorEq] at mem
    exact (mem_sdiff.mp xm).2 (mem_biUnion.mpr ⟨j.val,mem_range.mpr j.isLt,mem⟩)
  have zero : successor (4:Fin 5)=0 := by decide
  have pos := edge_side (by decide : 2≤5) (h'.window_turns room occ' small i) 4 center
  rw [zero] at pos
  have m (j) := F.inner j
  have dv := h'.center_mem
  have nv (j) := h'.island.1 (mem_sdiff.mp (mem_filter.mp (m j)).1).1
  have nd (j) : F.q j≠d' := fun eq => (mem_sdiff.mp depth).2 (eq ▸ m j)
  have strict : 0<planarOrientation d' (F.q 4) (F.q 0) := by
    rw [orientation_cyclic]
    exact lt_of_le_of_ne pos (orientation_nonzero gp (nv 4) (nv 0) dv (F.q.injective.ne (by decide)) (nd _) (nd _)).symm
  have cv := F.replacement_convex rfl strict av (layer_convex W) rA rU inside abs_
  have uv := h'.island.1
  have dU := (mem_sdiff.mp (mem_sdiff.mp depth).1).1
  have less := strict_replacement av (layer_convex W) non minimal
    (Finset.union_subset (rA.trans av) (F.added_inside.trans uv)) (by
      intro x hx; exact (mem_union.mp hx).elim (fun hr => subset_convexHull ℝ _ (rA hr)) (fun ha => inside (F.added_inside ha)))
    ⟨d',mem_union_right R (F.mem_added.mpr (Or.inr (Or.inr (Or.inl rfl)))),fun da => Finset.disjoint_left.mp dis da dU⟩ cv
  have cut : A.card-(sectorRun S i 5).card≤R.card := le_card_sdiff _ _
  have total := card_union_of_disjoint (rU.mono_right F.added_inside)
  rw [total,F.added_card] at less
  omega

end
end ConvexHoles.Hexagon
