import ColorfulKK.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

namespace ColorfulKK.Graph
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {r : ℕ} (G : Graph V r)

def Complete := ∀ ⦃x y⦄, x≠y → (G.color x y).isSome=true

/-- The three edges exist and have pairwise distinct colors. -/
def Rainbow (x y z : V) := x≠y ∧ x≠z ∧ y≠z ∧
  (G.color x y).isSome=true ∧ (G.color x z).isSome=true ∧ (G.color y z).isSome=true ∧
  G.color x y≠G.color x z ∧ G.color x y≠G.color y z ∧ G.color x z≠G.color y z

def neighbors (x : V) (c : Fin r) := univ.filter fun y=>G.color x y=some c
def extensions (x y : V) := univ.filter fun z=>G.Rainbow x y z
def line (x : V) (c : Fin r) := insert x (G.neighbors x c)
def lines (c : Fin r) := univ.image (fun x=>G.line x c)

omit [Fintype V] in
theorem rainbow_swap (x y z : V) : G.Rainbow x y z ↔ G.Rainbow y x z := by
  simp only [Rainbow,G.symm y x]; tauto

theorem self_off_neighbors (x : V) (c : Fin r) : x∉G.neighbors x c := by simp [neighbors,G.loopless]

@[simp] theorem mem_line {x y : V} {c : Fin r} : y∈G.line x c ↔ y=x ∨ G.color x y=some c := by
  simp [line,neighbors]

theorem line_symm {x y : V} {c : Fin r} : y∈G.line x c ↔ x∈G.line y c := by
  simp only [mem_line,G.symm y x]; tauto

/-- The two numerical hypotheses of Lemma 6.4. -/
structure PlaneCounts : Prop where
  colors : 3≤r
  points : Fintype.card V=(r-1)^2
  complete : G.Complete
  degree : ∀x y c,G.color x y=some c → (G.neighbors x c).card=r-2
  rainbow : ∀x y,x≠y → (G.extensions x y).card=(r-1)*(r-2)

private theorem count_identity {r : ℕ} (hr : 3≤r) :
    (r-1)^2=(r-1)*(r-2)+(r-2)+1 ∧ r*(r-2)+1=(r-1)^2 := by
  obtain ⟨q,eq⟩ := Nat.exists_eq_add_of_le hr
  subst r
  rw [show 3+q-1=q+2 by omega,show 3+q-2=q+1 by omega]
  constructor <;> ring

theorem saturated (h : G.PlaneCounts) {x y : V} {c : Fin r} (col : G.color x y=some c) :
    G.line x c∪G.extensions x y=univ := by
  have xy : x≠y := by rintro rfl; simp [G.loopless] at col
  have dis : Disjoint (G.line x c) (G.extensions x y) := by
    apply disjoint_left.mpr
    intro z zc zr
    have rb := (mem_filter.mp zr).2
    obtain rfl|color := G.mem_line.mp zc
    · exact rb.2.1 rfl
    · exact rb.2.2.2.2.2.2.1 (col.trans color.symm)
  apply eq_univ_of_card
  rw [card_union_of_disjoint dis,line,card_insert_of_notMem (G.self_off_neighbors x c),
    h.degree x y c col,h.rainbow x y xy,h.points]
  have id := (count_identity h.colors).1
  omega

theorem monochrome (h : G.PlaneCounts) {x y z : V} {c : Fin r}
    (xy : G.color x y=some c) (xz : G.color x z=some c) (diff : y≠z) : G.color y z=some c := by
  have yx : G.color y x=some c := (G.symm y x).trans xy
  have present : z∈G.line y c∪G.extensions y x := by rw [G.saturated h yx]; simp
  rcases mem_union.mp present with inLine|rb
  · exact (G.mem_line.mp inLine).resolve_left diff.symm
  · have sw := (G.rainbow_swap x y z).mpr (mem_filter.mp rb).2
    exact (sw.2.2.2.2.2.2.1 (xy.trans xz.symm)).elim

theorem every_color (h : G.PlaneCounts) (x : V) (c : Fin r) : (G.neighbors x c).Nonempty := by
  have cover : univ.erase x⊆(univ : Finset (Fin r)).biUnion (G.neighbors x) := by
    intro y hy
    obtain ⟨ne,_⟩ := mem_erase.mp hy
    have existsColor := h.complete ne.symm
    cases he : G.color x y with
    | none => simp [he] at existsColor
    | some b => exact mem_biUnion.mpr ⟨b,mem_univ _,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  by_contra empty
  have sub : univ.erase x⊆(univ.erase c).biUnion (G.neighbors x) := by
    intro y hy
    obtain ⟨b,_,hit⟩ := mem_biUnion.mp (cover hy)
    exact mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨fun eq=>empty ⟨y,eq ▸ hit⟩,mem_univ _⟩,hit⟩
  have cap (b : Fin r) : (G.neighbors x b).card≤r-2 := by
    rcases (G.neighbors x b).eq_empty_or_nonempty with zero|⟨y,hy⟩
    · simp [zero]
    · exact (h.degree x y b (mem_filter.mp hy).2).le
  have bound := (card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_card_nsmul _ _ (r-2) (fun b _=>cap b)))
  simp only [card_erase_of_mem,mem_univ,card_univ,Fintype.card_fin,nsmul_eq_mul] at bound
  have id := (count_identity h.colors).1
  change Fintype.card V-1≤(r-1)*(r-2) at bound
  rw [h.points] at bound
  have pos := h.colors
  omega

theorem line_size (h : G.PlaneCounts) (x : V) (c : Fin r) : (G.line x c).card=r-1 := by
  obtain ⟨y,hy⟩ := G.every_color h x c
  rw [line,card_insert_of_notMem (G.self_off_neighbors x c),h.degree x y c (mem_filter.mp hy).2]
  have hr := h.colors
  omega

theorem line_eq_of_mem (h : G.PlaneCounts) {x y : V} {c : Fin r} (mem : y∈G.line x c) :
    G.line y c=G.line x c := by
  have sub {u v : V} (m : u∈G.line v c) : G.line u c⊆G.line v c := by
    intro z hz
    obtain rfl|uv := G.mem_line.mp m
    · exact hz
    obtain rfl|uz := G.mem_line.mp hz
    · exact G.mem_line.mpr (Or.inr uv)
    by_cases eq : v=z
    · exact G.mem_line.mpr (Or.inl eq.symm)
    exact G.mem_line.mpr (Or.inr (G.monochrome h ((G.symm u v).trans uv) uz eq))
  exact Subset.antisymm (sub mem) (sub (G.line_symm.mp mem))

end
end ColorfulKK.Graph
