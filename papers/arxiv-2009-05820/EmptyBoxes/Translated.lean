import EmptyBoxes.ShrunkBox
import EmptyBoxes.BadShifts

namespace EmptyBoxes
open Finset
open scoped Classical
noncomputable section

def shiftBox {d : ℕ} (p : Fin d → ℕ) (r : ℕ) (B : Box d) : Box d :=
  ⟨fun i => B.lo i-gridShift (p i) r, fun i => B.hi i-gridShift (p i) r⟩

def translatedPoints {d : ℕ} (p : Fin d → ℕ) (P : Finset (Point d)) : Finset (Point d) :=
  univ.biUnion (fun r : Fin (d+1) => P.image (fun x i => x i+gridShift (p i) r.val))

/-- Superimposing the d+1 translates hits every box of volume 1/n
whose i-th lower endpoint is at least 1/pᵢ. -/
theorem translated_hitting {d n : ℕ} (hd : 0<d) (p : Fin d → ℕ) (prime : ∀ i,(p i).Prime)
    (large : ∀ i,2*d+1<p i) (P : Finset (Point d))
    (hits : ∀ G : GoodPair p n, ∃ x∈P,G.Mem x) :
    let Q := translatedPoints p P
    Q.card≤(d+1)*P.card ∧
      ∀ B : Box d, B.InUnit → (∀ i,1/(p i:ℝ)≤B.lo i) → B.vol=1/(n:ℝ) →
        ∃ x∈Q,B.Contains x := by
  let trans (r : Fin (d+1)) (x : Point d) (i : Fin d) := x i+gridShift (p i) r.val
  let Q := univ.biUnion (fun r : Fin (d+1) => P.image (trans r))
  change Q.card≤(d+1)*P.card ∧ _
  constructor
  · calc Q.card ≤ ∑ r : Fin (d+1),(P.image (trans r)).card := card_biUnion_le
         _ ≤ ∑ _ : Fin (d+1),P.card := sum_le_sum (fun _ _ => card_image_le)
         _ = _ := by simp
  · intro B unit inset vol
    have good : ∃ r : Fin (d+1),∀ i,¬BadInterval (p i) ((shiftBox p r.val B).lo i)
          ((shiftBox p r.val B).hi i) := by
      by_contra! all
      choose coord bad using all
      have inj : Function.Injective coord := by
        intro r t eq
        have h := bad t
        rw [←eq] at h
        have h₁ := bad r
        have pi := large (coord r)
        exact Fin.ext (claim8 (prime _) pi (by omega) (by omega : r.val≤d) (by omega : t.val≤d) h₁ h)
      have := Fintype.card_le_of_injective coord inj
      simp at this
    obtain ⟨r,clean⟩ := good
    let A := shiftBox p r.val B
    have uA : A.InUnit := by
      intro i
      have pi := large i
      have pp : (0:ℝ)<p i := by exact_mod_cast (show 0<p i by omega)
      have pm : (2:ℝ)*d+1 < p i := by exact_mod_cast pi
      have rr : (r.val:ℝ)≤d := by exact_mod_cast (show r.val≤d by omega)
      have pm' : 0<(p i:ℝ)-1 := by linarith [Nat.cast_nonneg (α:=ℝ) d]
      have nonneg : 0≤gridShift (p i) r.val := by dsimp [gridShift]; positivity
      have sh : gridShift (p i) r.val≤1/(p i:ℝ) := by
        dsimp [gridShift]
        field_simp
        nlinarith only [mul_lt_mul_of_pos_right pm pp,mul_le_mul_of_nonneg_right rr pp.le]
      change 0≤B.lo i-_ ∧ B.lo i-_ < B.hi i-_ ∧ B.hi i-_≤1
      exact ⟨sub_nonneg.mpr (sh.trans (inset i)),sub_lt_sub_right (unit i).2.1 _,
        (sub_le_self _ nonneg).trans (unit i).2.2⟩
    have volA : A.vol=B.vol := by simp [A,shiftBox,Box.vol]
    obtain ⟨G,sub⟩ := claim7 hd p large A uA (volA.trans vol) clean
    obtain ⟨x,hx,hit⟩ := hits G
    refine ⟨trans r x,mem_biUnion.mpr ⟨r,mem_univ _,mem_image_of_mem _ hx⟩,?_⟩
    intro i
    have ⟨lo,hi⟩ := sub x hit i
    change B.lo i-gridShift (p i) r.val<x i at lo
    change x i<B.hi i-gridShift (p i) r.val at hi
    dsimp [trans]
    constructor <;> linarith

end
end EmptyBoxes
