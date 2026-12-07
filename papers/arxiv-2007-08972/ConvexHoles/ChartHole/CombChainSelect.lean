import ConvexHoles.ChartHole.ColumnSelection
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- The separation at a height split puts each lower-rank intermediate point
strictly below the segment drawn to a higher-rank endpoint. -/
def CombChord {E : Type*} (X Z : E → ℝ) (T : Finset E) (rank : E → ℕ) : Prop :=
  ∀ a ∈ T, ∀ u ∈ T, ∀ b ∈ T, rank a < rank b → rank u < rank b →
    ∀ s : ℝ, 0<s → s<1 → X u = (1-s)*X a+s*X b → X a ≠ X b →
    Z u < (1-s)*Z a+s*Z b

private theorem below_two_ranks {E : Type*} {X Z : E → ℝ} {T : Finset E} {rank : E → ℕ}
    (chord : CombChord X Z T rank) {a u b : E} (ha : a ∈ T) (hu : u ∈ T) (hb : b ∈ T)
    (au : X a < X u) (ub : X u < X b)
    (ranks : rank a < rank b ∧ rank u < rank b ∨ rank b < rank a ∧ rank u < rank a) :
    (X b-X a)*(Z u-Z a)-(Z b-Z a)*(X u-X a)<0 := by
  let s := (X u-X a)/(X b-X a)
  have ab := au.trans ub
  have dpos := sub_pos.mpr ab
  have sp : 0<s := div_pos (sub_pos.mpr au) dpos
  have sl : s<1 := (div_lt_one dpos).mpr (by linarith)
  have se : s*(X b-X a)=X u-X a := div_mul_cancel₀ _ dpos.ne'
  have xe : X u=(1-s)*X a+s*X b := by nlinarith only [se]
  have ze : Z u < (1-s)*Z a+s*Z b := by
    rcases ranks with h|h
    · exact chord a ha u hu b hb h.1 h.2 s sp sl xe ab.ne
    · have d := chord b hb u hu a ha h.1 h.2 (1-s) (by linarith) (by linarith)
          (by linarith only [xe]) ab.ne'
      linarith only [d]
  have zh : Z u-Z a<s*(Z b-Z a) := by linarith only [ze]
  have hp := mul_lt_mul_of_pos_right zh dpos
  calc
    (X b-X a)*(Z u-Z a)-(Z b-Z a)*(X u-X a)
      = (Z u-Z a)*(X b-X a)-(s*(Z b-Z a))*(X b-X a) := by rw [←se]; ring
    _ < 0 := sub_neg.mpr hp

/-- Number of points needed in one side of the original height path. -/
def combThreshold (D M k : ℕ) : ℕ := D * columnThreshold M (k+k)

theorem comb_select {E : Type*} (X Z : E → ℝ) (T : Finset E) (rank : E → ℕ)
    (D M k : ℕ) (size : combThreshold D M k < T.card)
    (columns : ∀ x, (T.filter (fun e => X e=x)).card ≤ D)
    (layers : ∀ r, (T.filter (fun e => rank e=r)).card ≤ M)
    (ordered : ∀ a ∈ T, ∀ b ∈ T, rank a<rank b → Z a<Z b)
    (chord : CombChord X Z T rank) :
    ∃ p : Fin k → E, (∀ i, p i ∈ T) ∧ StrictMono (fun i => X (p i)) ∧
      (∀ i, ∀ u ∈ T, X u=X (p i) → Z u ≤ Z (p i)) ∧
      ∀ i j : Fin k, i<j → ∀ u ∈ T, X (p i)<X u → X u<X (p j) →
        (X (p j)-X (p i))*(Z u-Z (p i))-(Z (p j)-Z (p i))*(X u-X (p i))<0 := by
  classical
  let C := T.image X
  have tpos : T.Nonempty := card_pos.mp (Nat.zero_lt_of_lt size)
  let fallback := tpos.choose
  have rep_exists (x : ℝ) : ∃ e : E, x ∈ C → e ∈ T ∧ X e=x ∧
      ∀ u ∈ T, X u=x → Z u≤Z e := by
    by_cases hx : x ∈ C
    · obtain ⟨u,hu,xu⟩ := mem_image.mp hx
      have pos : (T.filter (fun a => X a=x)).Nonempty := ⟨u,mem_filter.mpr ⟨hu,xu⟩⟩
      obtain ⟨e,he,top⟩ := exists_max_image _ Z pos
      exact ⟨e,fun _ => ⟨(mem_filter.mp he).1,(mem_filter.mp he).2,
        fun v hv vx => top v (mem_filter.mpr ⟨hv,vx⟩)⟩⟩
    · exact ⟨fallback,fun h => (hx h).elim⟩
  choose rep prop using rep_exists
  let key := fun x => rank (rep x)
  have cap (r) : (C.filter (fun x => key x=r)).card ≤ M := by
    let U := C.filter (fun x => key x=r)
    have inj : Set.InjOn rep (U : Set ℝ) := by
      intro x hx y hy eq
      exact (prop x (mem_filter.mp hx).1).2.1.symm.trans
        ((congrArg X eq).trans (prop y (mem_filter.mp hy).1).2.1)
    have sub : U.image rep ⊆ T.filter (fun e => rank e=r) := by
      intro e he
      obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨(prop _ (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
    exact (card_image_of_injOn inj ▸ card_le_card sub).trans (layers r)
  have cardb := card_le_mul_card_image (f:=X) T D (fun x _ => columns x)
  have large : columnThreshold M (k+k) ≤ C.card := by
    by_contra! wrong
    have h := Nat.mul_le_mul_left D wrong.le
    exact (not_le_of_gt size) (cardb.trans h)
  obtain ⟨right,A,hA,chain⟩ := column_chain_exists C key M k cap large
  let x := A.orderEmbOfFin hA
  let p := fun i => rep (x i)
  have xA (i) : x i ∈ A := orderEmbOfFin_mem _ _ _
  have spec (i) := prop (x i) (chain.subset (xA i))
  have px (i) : X (p i)=x i := (spec i).2.1
  have lower (u) (hu : u ∈ T) : rank u ≤ key (X u) := by
    have h := prop (X u) (mem_image_of_mem X hu)
    exact le_of_not_gt (fun bad => (h.2.2 u hu rfl).not_gt (ordered _ h.1 _ hu bad))
  refine ⟨p,fun i => (spec i).1,fun i j h => by simpa only [px] using x.strictMono h,
    fun i u hu eq => (spec i).2.2 u hu (eq.trans (px i)),?_⟩
  intro i j ij u hu iu uj
  have iuj := (px i) ▸ iu
  have ujx := (px j) ▸ uj
  have qi := mem_image_of_mem X hu
  have h := chain.ordered _ (xA i) _ (xA j) (x.strictMono ij)
  apply below_two_ranks chord (spec i).1 hu (spec j).1 iu uj
  cases right
  · exact Or.inr ⟨h.1,(lower u hu).trans_lt (h.2 _ qi iuj ujx)⟩
  · exact Or.inl ⟨h.1,(lower u hu).trans_lt (h.2 _ qi iuj ujx)⟩

end
end ConvexHoles
