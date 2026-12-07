import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Max

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- A finite bound for the successive choices of the least element and
a homogeneous reservoir of remaining elements. -/
def reservoirSize (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => b (reservoirSize b m)+1

private theorem single_color {X C : Type*} [DecidableEq X] [Fintype C] [Nonempty C]
    (f : X → C) (S : Finset X) (m : ℕ) (large : Fintype.card C*m≤S.card) :
    ∃T⊆S,T.card=m ∧ ∃c,∀z∈T,f z=c := by
  obtain ⟨c,_,fiber⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (s:=S) (t:=univ)
    (f:=f) (n:=m) (fun _ _ => mem_univ _) univ_nonempty (by simpa using large)
  obtain ⟨T,incl,size⟩ := exists_subset_card_eq fiber
  exact ⟨T,incl.trans (filter_subset ..),size,c,fun z hz => (mem_filter.mp (incl hz)).2⟩

private theorem end_homogeneous {X C : Type*} [LinearOrder X] [Fintype C] [Nonempty C]
    (P : X → C → Finset X → Prop) (b : ℕ → ℕ)
    (shrink : ∀ x c {U W},U⊆W → P x c W → P x c U)
    (localColor : ∀ m x (S : Finset X),b m≤S.card → ∃T⊆S,T.card=m ∧ ∃c,P x c T)
    (m : ℕ) (S : Finset X) (large : reservoirSize b (Fintype.card C*m)≤S.card) :
    ∃T⊆S,T.card=m ∧ ∃c,∀x∈T,P x c (T.filter (x<·)) := by
  have build (k : ℕ) (S : Finset X) (large : reservoirSize b k≤S.card) :
      ∃U⊆S,U.card=k ∧ ∀x∈U,∃c,P x c (U.filter (x<·)) := by
    induction k generalizing S with
    | zero => exact ⟨∅,empty_subset _,card_empty,by simp⟩
    | succ k ih =>
      change b (reservoirSize b k)+1≤S.card at large
      have nonempty := card_pos.mp (by omega : 0<S.card)
      let x := S.min' nonempty
      have xs : x∈S := min'_mem _ _
      have room : b (reservoirSize b k)≤(S.erase x).card := by rw [card_erase_of_mem xs]; omega
      obtain ⟨R,rs,szR,c,hom⟩ := localColor (reservoirSize b k) x (S.erase x) room
      obtain ⟨U,ur,sz,colors⟩ := ih R szR.ge
      have us : U⊆S.erase x := ur.trans rs
      have xu : x∉U := fun hit => (mem_erase.mp (us hit)).1 rfl
      refine ⟨insert x U,insert_subset xs (us.trans (erase_subset ..)),by rw [card_insert_of_notMem xu,sz],?_⟩
      intro y hy
      rcases mem_insert.mp hy with eq|inU
      · subst y
        refine ⟨c,shrink _ _ ?_ hom⟩
        intro a ha
        obtain ⟨member,gt⟩ := mem_filter.mp ha
        exact ur ((mem_insert.mp member).resolve_left gt.ne')
      · obtain ⟨d,h⟩ := colors y inU
        refine ⟨d,shrink _ _ ?_ h⟩
        intro a ha
        obtain ⟨member,gt⟩ := mem_filter.mp ha
        refine mem_filter.mpr ⟨(mem_insert.mp member).resolve_left ?_,gt⟩
        rintro rfl
        exact (min'_le _ _ (mem_erase.mp (us inU)).2).not_gt gt
  obtain ⟨U,us,sz,h⟩ := build (Fintype.card C*m) S large
  let shade (x : X) := if hx : x∈U then (h x hx).choose else Classical.choice ‹Nonempty C›
  obtain ⟨T,tu,size,c,col⟩ := single_color shade U m sz.ge
  refine ⟨T,tu.trans us,size,c,fun x hx => ?_⟩
  have member := tu hx
  have eq : (h x member).choose=c := by simpa [shade,member] using col x hx
  exact eq ▸ shrink x _ (filter_subset_filter _ tu) (h x member).choose_spec

def orderedPairBound (colors m : ℕ) := reservoirSize (colors*·) (colors*m)

theorem homogeneous_pairs {X C : Type*} [LinearOrder X] [Fintype C] [Nonempty C]
    (color : X → X → C) (m : ℕ) (S : Finset X) (large : orderedPairBound (Fintype.card C) m≤S.card) :
    ∃T⊆S,T.card=m ∧ ∃c,∀x∈T,∀y∈T,x<y → color x y=c := by
  obtain ⟨T,sub,size,c,h⟩ := end_homogeneous (C:=C) (fun x c U => ∀y∈U,color x y=c)
    (Fintype.card C*·) (fun _ _ _ _ incl prop y mem => prop y (incl mem))
    (fun n x U large => single_color (color x) U n large) m S large
  exact ⟨T,sub,size,c,fun x hx y hy lt => h x hx y (mem_filter.mpr ⟨hy,lt⟩)⟩

def orderedTripleBound (colors m : ℕ) := reservoirSize (orderedPairBound colors) (colors*m)

/-- Finite ordered Ramsey theorem for triples and any finite color type.
The bound depends only on the number of colors and the desired size. -/
theorem homogeneous_triples {X C : Type*} [LinearOrder X] [Fintype C] [Nonempty C]
    (color : X → X → X → C) (m : ℕ) (S : Finset X) (large : orderedTripleBound (Fintype.card C) m≤S.card) :
    ∃T⊆S,T.card=m ∧ ∃c,∀x∈T,∀y∈T,∀z∈T,x<y → y<z → color x y z=c := by
  obtain ⟨T,sub,size,c,h⟩ := end_homogeneous (C:=C) (fun x c U => ∀y∈U,∀z∈U,y<z → color x y z=c)
    (orderedPairBound (Fintype.card C)) (fun _ _ _ _ incl prop y hy z hz => prop y (incl hy) z (incl hz))
    (fun n x U large => homogeneous_pairs (color x) n U large) m S large
  exact ⟨T,sub,size,c,fun x hx y hy z hz xy yz =>
    h x hx y (mem_filter.mpr ⟨hy,xy⟩) z (mem_filter.mpr ⟨hz,xy.trans yz⟩) yz⟩

end
end ConvexHoles
