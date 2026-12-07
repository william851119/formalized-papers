import RedBlue.Sweep
import Mathlib.Data.Real.Basic

namespace RedBlue.Sweep
open Finset

private def reflect (e : ℝ × ℝ) : ℝ × ℝ := (-e.1,-e.2)

private theorem reflect_inj : Function.Injective reflect := by
  intro e f h
  exact Prod.ext (neg_injective (congrArg Prod.fst h)) (neg_injective (congrArg Prod.snd h))

private theorem reflect_slice (S : Finset ℝ) (e : ℝ × ℝ) :
    slice (S.image Neg.neg) (reflect e) = (slice (α:=ℝᵒᵈ) S e).image Neg.neg := by
  ext x
  constructor
  · intro h
    obtain ⟨mem,lo,hi⟩ := mem_slice.mp h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp mem
    exact mem_image.mpr ⟨a,mem_slice.mpr ⟨ha,(neg_le_neg_iff.mp lo),(neg_le_neg_iff.mp hi)⟩,rfl⟩
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨mem,lo,hi⟩ := mem_slice.mp ha
    exact mem_slice.mpr ⟨mem_image_of_mem _ mem,neg_le_neg lo,neg_le_neg hi⟩

private theorem reflect_slice_card (S : Finset ℝ) (e : ℝ × ℝ) :
    (slice (S.image Neg.neg) (reflect e)).card = (slice (α:=ℝᵒᵈ) S e).card := by
  rw [reflect_slice]
  exact card_image_of_injective (f:=fun x : ℝ => -x) (slice (α:=ℝᵒᵈ) S e) neg_injective

private noncomputable def reflectCover {R B : Finset ℝ} (c : Cover (α:=ℝᵒᵈ) R B) :
    Cover (R.image Neg.neg) (B.image Neg.neg) where
  blocks := c.blocks.image reflect
  good e he := by
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    have g := c.good f hf
    refine ⟨mem_image_of_mem _ g.left_mem,mem_image_of_mem _ g.right_mem,neg_lt_neg g.lt,?_⟩
    rw [reflect_slice_card, reflect_slice_card]
    exact g.count
  apart e he f hf ne := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
    exact (c.apart u hu v hv (fun h => ne (congrArg reflect h))).imp neg_lt_neg neg_lt_neg
  covers := by
    rw [card_image_of_injective _ neg_injective,Finset.sum_image (fun x _ y _ h => reflect_inj h)]
    refine c.covers.trans (Nat.mul_le_mul_left 2 (le_of_eq ?_))
    exact sum_congr rfl (fun e _ => (reflect_slice_card R e).symm)

/-- Write the reverse angular scan as an ordinary increasing scan on negated angles. -/
theorem balanced_sweep_real (R B : Finset ℝ) (dis : Disjoint R B)
    (two : 2≤R.card) (balance : R.card≤B.card) :
    Nonempty (Cover R B) ∨ Nonempty (Cover (R.image Neg.neg) (B.image Neg.neg)) := by
  rcases balanced_sweep R B dis two balance with h|h
  · exact Or.inl h
  · exact Or.inr (h.map reflectCover)

end RedBlue.Sweep
