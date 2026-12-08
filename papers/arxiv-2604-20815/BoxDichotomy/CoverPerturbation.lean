import BoxDichotomy.BicliqueCover
import Mathlib.Data.Fintype.EquivFin

namespace BoxDichotomy.Cover
open Finset
open scoped Classical
noncomputable section
variable {D X : Type*} [Fintype D] [Fintype X]

def endpoint (B : Box D) (j : D) (s : Bool) := if s then B.hi j else B.lo j

def enlarge (B : Box D) (r : ℝ) (hr : 0≤r) : Box D where
  lo j := B.lo j-r
  hi j := B.hi j+r
  valid j := by linarith [B.valid j]

/-- The enlargement used on pp. 13–14. Distinct positive radii can be chosen arbitrarily
small. In each coordinate, endpoints of distinct enlarged boxes are distinct and the
intersection graph on all original labels is preserved. -/
theorem general_position (A : X→Box D) {cap : ℝ} (cap_pos : 0<cap) :
    ∃ r : X→ℝ, ∃ hr : ∀x,0<r x,(∀x,r x<cap) ∧ Function.Injective r ∧
      (∀x j,(enlarge (A x) (r x) (hr x).le).lo j < (enlarge (A x) (r x) (hr x).le).hi j) ∧
      (∀x y,x≠y → ∀j s t,endpoint (enlarge (A x) (r x) (hr x).le) j s ≠
        endpoint (enlarge (A y) (r y) (hr y).le) j t) ∧
      ∀x y, Meet (enlarge (A x) (r x) (hr x).le) (enlarge (A y) (r y) (hr y).le) ↔ Meet (A x) (A y) := by
  let coords : Finset ℝ := univ.image (fun p : X×D×Bool=>endpoint (A p.1) p.2.1 p.2.2)
  have loc (x : X) (j : D) (s : Bool) : endpoint (A x) j s∈coords := mem_image.mpr ⟨(x,j,s),mem_univ _,rfl⟩
  let pairs := (coords ×ˢ coords).filter (fun z=>z.1<z.2)
  let gaps : Finset ℝ := insert cap (pairs.image (fun z=>z.2-z.1))
  have has : gaps.Nonempty := ⟨cap,mem_insert_self ..⟩
  let c := gaps.min' has
  have cp : 0<c := by
    change 0<gaps.min' has
    rcases mem_insert.mp (min'_mem gaps has) with eq|hit
    · rwa [eq]
    obtain ⟨z,hz,eq⟩ := mem_image.mp hit
    exact eq ▸ sub_pos.mpr (mem_filter.mp hz).2
  have small : c≤cap := min'_le _ _ (mem_insert_self ..)
  have gap {x y : ℝ} (hx : x∈coords) (hy : y∈coords) (xy : x<y) : c≤y-x :=
    min'_le _ _ (mem_insert_of_mem (mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,xy⟩,rfl⟩))
  let w := c/(4*(Fintype.card X+1:ℝ))
  have wp : 0<w := by dsimp [w]; positivity
  let tag (x : X) : ℝ := ((Fintype.equivFin X x).val:ℝ)+1
  let r (x : X) := tag x*w
  have hr (x : X) : 0<r x := by dsimp [r,tag]; positivity
  have maxr (x : X) : 4*r x≤c := by
    have le : tag x≤(Fintype.card X:ℝ)+1 := by
      dsimp [tag]
      have h : (((Fintype.equivFin X x).val : ℕ):ℝ)≤Fintype.card X := by exact_mod_cast (Fintype.equivFin X x).isLt.le
      linarith
    have eq : 4*(((Fintype.card X:ℝ)+1)*w)=c := by
      dsimp [w]; field_simp
    linarith [mul_le_mul_of_nonneg_right le wp.le]
  have inj : Function.Injective r := by
    intro x y eq
    have tags : tag x=tag y := mul_right_cancel₀ wp.ne' eq
    apply (Fintype.equivFin X).injective
    apply Fin.ext
    exact_mod_cast (add_right_cancel tags : ((Fintype.equivFin X x).val:ℝ)=(Fintype.equivFin X y).val)
  let E (x : X) := enlarge (A x) (r x) (hr x).le
  have order (x y : X) (j : D) (s t : Bool) (lt : endpoint (A x) j s < endpoint (A y) j t) :
      endpoint (E x) j s<endpoint (E y) j t := by
    have diff := gap (loc x j s) (loc y j t) lt
    have u := maxr x
    have v := maxr y
    cases s <;> cases t <;> simp only [endpoint,E,enlarge,Bool.false_eq_true,if_false,if_true] at diff ⊢ <;>
      linarith [hr x,hr y]
  refine ⟨r,hr,fun x=>by linarith [maxr x],inj,fun x j=>?_,?_,?_⟩
  · change (A x).lo j-r x<(A x).hi j+r x
    linarith [(A x).valid j,hr x]
  · intro x y ne j s t
    rcases lt_trichotomy (endpoint (A x) j s) (endpoint (A y) j t) with h|eq|h
    · exact (order x y j s t h).ne
    · intro same
      have neq := fun e : r x=r y=>ne (inj e)
      cases s <;> cases t <;> simp only [endpoint,enlarge,Bool.false_eq_true,if_false,if_true] at same eq <;>
        first | exact neq (by linarith) | linarith [hr x,hr y]
    · exact (order y x j t s h).ne'
  · intro x y
    rw [meet_iff,meet_iff]
    constructor
    · intro h j
      refine ⟨le_of_not_gt (fun bad=>?_),le_of_not_gt (fun bad=>?_)⟩
      · exact (order y x j true false bad).not_ge (h j).1
      · exact (order x y j true false bad).not_ge (h j).2
    · intro h j
      change (A x).lo j-r x≤(A y).hi j+r y ∧ (A y).lo j-r y≤(A x).hi j+r x
      constructor <;> linarith [(h j).1,(h j).2,hr x,hr y]

/-- At scale one the whole graph is a single partial tile. -/
theorem scale_one {Y : Type*} [Fintype Y] (R : X→Y→Prop) :
    ∃ C : Certificate R (Fintype.card X/1) (Fintype.card Y/1),C.tiles.card=1 := by
  refine ⟨{ tiles := {(univ,univ)}
            good := ?_
            covers := ?_ },card_singleton _⟩
  · rintro T h
    obtain rfl := mem_singleton.mp h
    exact Or.inr (by simp [short])
  · intro x y _
    exact ⟨(univ,univ),mem_singleton_self _,mem_univ _,mem_univ _⟩

end
end BoxDichotomy.Cover
