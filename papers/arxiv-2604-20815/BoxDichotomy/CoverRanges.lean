import BoxDichotomy.CoverDyadic
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Real.Basic

namespace BoxDichotomy.Cover
open Finset
open scoped Classical
noncomputable section

/-- Sort labelled endpoints, breaking ties by an arbitrary enumeration of the labels. -/
theorem ranked {X K : Type*} [Fintype X] [LinearOrder K] (pos : X→K) :
    ∃e : Fin (Fintype.card X) ≃ X, Monotone (fun i=>pos (e i)) := by
  let key (x : X) : K ×ₗ Fin (Fintype.card X) := toLex (pos x,Fintype.equivFin X x)
  have inj : Function.Injective key := fun _ _ h=>(Fintype.equivFin X).injective
    (congrArg (fun z : K ×ₗ Fin (Fintype.card X)=>(ofLex z).2) h)
  letI := LinearOrder.lift' key inj
  let e := Fintype.orderIsoFinOfCardEq X rfl
  exact ⟨e.toEquiv,fun i j h=>Prod.Lex.monotone_fst (key (e i)) (key (e j)) (e.monotone h)⟩

theorem initial {n : ℕ} (P : Fin n→Prop) (down : ∀{i j},i≤j → P j→P i) (x : Fin n) :
    P x ↔ x.val < (univ.filter P).card := by
  constructor
  · intro yes
    have cap : Iic x⊆univ.filter P := fun i hi=>mem_filter.mpr ⟨mem_univ _,down (mem_Iic.mp hi) yes⟩
    have h := card_le_card cap
    simpa [Fin.card_Iic] using h
  · intro h
    by_contra no
    have cap : univ.filter P ⊆ Iio x := by
      intro i hi
      apply mem_Iio.mpr
      exact lt_of_not_ge (fun le=>no (down le (mem_filter.mp hi).2))
    have b := card_le_card cap
    simp [Fin.card_Iio] at b
    omega

/-- Incidence between ordered points and arbitrary closed intervals becomes a half-open run
of integer ranks for each interval, including when several point values agree. -/
theorem interval_ranks {X Y : Type*} [Fintype X] (pos : X→ℝ) (lo hi : Y→ℝ) :
    ∃(e : X ≃ Fin (Fintype.card X)) (a b : Y→ℕ), (∀y,b y≤Fintype.card X) ∧
      ∀x y, (lo y≤pos x ∧ pos x≤hi y) ↔ a y≤(e x).val ∧ (e x).val<b y := by
  obtain ⟨f,mono⟩ := ranked pos
  let A y := (univ : Finset (Fin (Fintype.card X))).filter (fun i=>pos (f i)<lo y)
  let B y := (univ : Finset (Fin (Fintype.card X))).filter (fun i=>pos (f i)≤hi y)
  refine ⟨f.symm,fun y=>(A y).card,fun y=>(B y).card,fun y=>by simpa using card_le_univ (B y),?_⟩
  intro x y
  have l := initial (fun i=>pos (f i)<lo y) (fun h t=>(mono h).trans_lt t) (f.symm x)
  have r := initial (fun i=>pos (f i)≤hi y) (fun h t=>(mono h).trans t) (f.symm x)
  rw [f.apply_symm_apply] at l r
  exact and_congr (by simpa only [not_lt] using not_congr l) r

/-- Membership in a closed intersection is witnessed by the lower endpoint of one interval. -/
theorem overlap_lower {a b c d : ℝ} (ha : a≤b) (hc : c≤d) :
    (a≤d ∧ c≤b) ↔ (c≤a ∧ a≤d) ∨ (a≤c ∧ c≤b) := by
  rcases le_total a c with ac|ca <;> constructor
  · exact fun h=>Or.inr ⟨ac,h.2⟩
  · rintro (h|h); exact ⟨h.2,h.1.trans ha⟩; exact ⟨h.1.trans hc,h.2⟩
  · exact fun h=>Or.inl ⟨ca,h.1⟩
  · rintro (h|h); exact ⟨h.2,h.1.trans ha⟩; exact ⟨h.1.trans hc,h.2⟩

end
end BoxDichotomy.Cover
