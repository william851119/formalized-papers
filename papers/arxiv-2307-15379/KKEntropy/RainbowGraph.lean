import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FinCases

namespace KKEntropy.Rainbow
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Only colors of two-element sets are inspected. The value none means a nonedge. -/
abbrev Coloring (V : Type*) := Finset V → Option (Fin 3)
def edges (C : Coloring V) (c : Fin 3) := (univ.powersetCard 2).filter fun e => C e=some c
def neighbors (C : Coloring V) (c : Fin 3) (x : V) := univ.filter fun y => y≠x ∧ C {x,y}=some c
def cross (C : Coloring V) (x : V) := neighbors C 1 x ×ˢ neighbors C 2 x
def redCross (C : Coloring V) (x : V) := (cross C x).filter fun p => C {p.1,p.2}=some 0
def redEdgesAt (C : Coloring V) (x : V) := (redCross C x).image fun p => ({p.1,p.2}:Finset V)
def rooted (C : Coloring V) (x : V) := (redEdgesAt C x).card
def triangles (C : Coloring V) :=
  (univ : Finset V).biUnion fun x => (redEdgesAt C x).image (insert x)

omit [DecidableEq V] in
@[simp] theorem mem_edges (C : Coloring V) (c : Fin 3) (e : Finset V) :
    e∈edges C c ↔ e.card=2 ∧ C e=some c := by simp [edges]
@[simp] theorem mem_neighbors (C : Coloring V) (c : Fin 3) (x y : V) :
    y∈neighbors C c x ↔ y≠x ∧ C {x,y}=some c := by simp [neighbors]
theorem neighbor_symm (C : Coloring V) (c : Fin 3) (x y : V) :
    y∈neighbors C c x ↔ x∈neighbors C c y := by
  simp only [mem_neighbors,pair_comm x y,ne_comm]
theorem color_exclusive {C : Coloring V} {i j : Fin 3} (ij : i≠j) {x y : V}
    (hi : y∈neighbors C i x) (hj : y∈neighbors C j x) : False :=
  ij (Option.some.inj ((mem_neighbors .. |>.mp hi).2.symm.trans (mem_neighbors .. |>.mp hj).2))

theorem cross_ne {C : Coloring V} {x : V} {p : V×V} (hp : p∈cross C x) : p.1≠p.2 :=
  fun eq => color_exclusive (by decide : (1:Fin 3)≠2) (mem_product.mp hp).1 (eq ▸ (mem_product.mp hp).2)

theorem pair_injective (C : Coloring V) (x : V) :
    Set.InjOn (fun p : V×V => ({p.1,p.2}:Finset V)) (cross C x : Set (V×V)) := by
  rintro ⟨a,b⟩ hab ⟨y,z⟩ hyz eq
  change ({a,b}:Finset V)={y,z} at eq
  have ay : a=y := by
    have h : a∈({y,z}:Finset V) := eq ▸ mem_insert_self ..
    rcases (by simpa only [mem_insert,mem_singleton] using h : a=y ∨ a=z) with h|h
    · exact h
    · exact (color_exclusive (by decide : (1:Fin 3)≠2) (mem_product.mp hab).1 (h ▸ (mem_product.mp hyz).2)).elim
  have bz : b=z := by
    have h : b∈({y,z}:Finset V) := eq ▸ mem_insert_of_mem (mem_singleton_self b)
    rcases (by simpa only [mem_insert,mem_singleton] using h : b=y ∨ b=z) with h|h
    · exact (color_exclusive (by decide : (1:Fin 3)≠2) (h ▸ (mem_product.mp hyz).1) (mem_product.mp hab).2).elim
    · exact h
  exact Prod.ext ay bz

theorem rooted_eq_cross (C : Coloring V) (x : V) : rooted C x=(redCross C x).card := by
  exact card_image_iff.mpr ((pair_injective C x).mono (filter_subset ..))

theorem red_at_sub (C : Coloring V) (x : V) : redEdgesAt C x⊆edges C 0 := by
  intro e he
  obtain ⟨p,hp,rfl⟩ := mem_image.mp he
  have ne := cross_ne (mem_filter.mp hp).1
  exact (mem_edges ..).mpr ⟨by simp [ne],(mem_filter.mp hp).2⟩

theorem red_avoids {C : Coloring V} {x : V} {e : Finset V} (he : e∈redEdgesAt C x) : x∉e := by
  obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp he
  obtain ⟨ag,bg⟩ := mem_product.mp (mem_filter.mp h).1
  have ax := ((mem_neighbors ..).mp ag).1
  have bx := ((mem_neighbors ..).mp bg).1
  simpa only [mem_insert,mem_singleton,not_or] using And.intro ax.symm bx.symm

theorem red_distinct_from_incident {C : Coloring V} {x : V} {e : Finset V} (he : e∈redEdgesAt C x)
    {v : V} (hv : v∈e) : C {x,v}≠some 0 := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp he
  obtain ⟨ag,bg⟩ := mem_product.mp (mem_filter.mp hp).1
  obtain h|h := (by simpa only [mem_insert,mem_singleton] using hv : v=p.1 ∨ v=p.2)
  · rw [h,((mem_neighbors ..).mp ag).2]; decide
  · rw [h,((mem_neighbors ..).mp bg).2]; decide

theorem unique_root {C : Coloring V} {x y : V} {e f : Finset V}
    (he : e∈redEdgesAt C x) (hf : f∈redEdgesAt C y) (eq : insert x e=insert y f) : x=y := by
  by_contra ne
  have xf : x∈f := (mem_insert.mp (eq ▸ mem_insert_self x e : x∈insert y f)).resolve_left ne
  have sub : f⊆insert x e := eq ▸ subset_insert y f
  have red := ((mem_edges ..).mp (red_at_sub C y hf)).2
  have size := ((mem_edges ..).mp (red_at_sub C y hf)).1
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<(f.erase x).card by rw [card_erase_of_mem xf,size]; decide)
  have ⟨vx,vf⟩ := mem_erase.mp hv
  have ve := (mem_insert.mp (sub vf)).resolve_left vx
  have two : ({x,v}:Finset V)=f := eq_of_subset_of_card_le
    (insert_subset xf (singleton_subset_iff.mpr vf)) (by simp [vx.symm,size])
  exact red_distinct_from_incident he ve (two ▸ red)

theorem triangle_count (C : Coloring V) : (triangles C).card=∑ x, rooted C x := by
  rw [triangles,card_biUnion]
  · apply sum_congr rfl
    intro x _
    apply card_image_iff.mpr
    intro e he f hf eq
    have erase := congrArg (fun s : Finset V => s.erase x) eq
    simpa only [erase_insert (red_avoids he),erase_insert (red_avoids hf)] using erase
  · intro x _ y _ ne
    apply disjoint_left.mpr
    intro t hx hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨f,hf,eq⟩ := mem_image.mp hy
    exact ne (unique_root he hf eq.symm)

end
end KKEntropy.Rainbow
