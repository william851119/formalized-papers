import ConvexHoles.ChartFormula
import Mathlib.Data.Finset.Max

namespace ConvexHoles
open Set Finset
open scoped Classical
noncomputable section

def axisWords (d m : ℕ) : BinaryWord m ↪ BinaryPoint (d+1) m where
  toFun b i := if i=0 then b else ⟨0,by positivity⟩
  inj' := by
    intro x y h
    simpa using congrFun h 0

/-- Actual points in the construction with every coordinate word after the first zero. -/
def axisSlice (d m : ℕ) : Finset (Space (d+1)) :=
  (Finset.univ.map (axisWords d m)).image (hortonPoint d m)

theorem axisSlice_card (d m : ℕ) : (axisSlice d m).card=2^m := by
  rw [axisSlice,Finset.card_image_of_injective _ (hortonPoint_injective d m),Finset.card_map]
  simp [BinaryWord]

theorem axisSlice_zero {d m : ℕ} {x : Space (d+1)} (hx : x∈axisSlice d m) (j : Fin (d+1)) (ne : j≠0) :
    x j=0 := by
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp hb
  rw [hortonPoint_coordinate]
  simp [axisWords,ne]

theorem convexPosition_on_axis {d : ℕ} (A : Finset (Space (d+1))) (cv : ConvexPosition A)
    (axis_ : ∀ x∈A,∀ j : Fin (d+1),j≠0 → x j=0) : A.card≤2 := by
  by_cases empty : A.Nonempty
  · obtain ⟨u,hu,lo⟩ := A.exists_min_image (fun v => v 0) empty
    obtain ⟨v,hv,hi⟩ := A.exists_max_image (fun v => v 0) empty
    apply (Finset.card_le_card (t:={u,v}) ?_).trans Finset.card_le_two
    intro x hx
    have middle : x 0∈segment ℝ (u 0) (v 0) := by
      rw [segment_eq_Icc (lo v hv)]
      exact ⟨lo x hx,hi x hx⟩
    obtain ⟨a,b,ha,hb,hs,eq⟩ := middle
    have seg : x∈segment ℝ u v := by
      refine ⟨a,b,ha,hb,hs,?_⟩
      ext j
      by_cases h : j=0
      · subst j
        exact eq
      · simp [PiLp.add_apply,PiLp.smul_apply,axis_ u hu j h,axis_ v hv j h,axis_ x hx j h]
    have ends := (mem_extremePoints_iff_forall_segment.mp (cv x hx)).2 u
      (subset_convexHull ℝ _ hu) v (subset_convexHull ℝ _ hv) seg
    simpa only [Finset.mem_insert,Finset.mem_singleton] using ends.imp Eq.symm Eq.symm
  · rw [Finset.not_nonempty_iff_eq_empty.mp empty]
    simp

theorem axisSlice_no_hole {d m l : ℕ} (large : 2<l) :
    ¬∃ A : Finset (Space (d+1)), A.card=l ∧ IsHole (axisSlice d m) A := by
  rintro ⟨A,eq,sub,cv,_⟩
  have := convexPosition_on_axis A cv fun x hx j ne => axisSlice_zero (sub hx) j ne
  omega

/-- Literal last-section assertion with no restrictions on the selected binary words. -/
def unrestrictedHortonHole (d : ℕ) : Prop :=
  ∃ N : ℕ,∀ m : ℕ,∀ Y : Finset (BinaryPoint (d+1) m), N≤Y.card →
    ∃ A : Finset (Space (d+1)), A.card=2^(d+1) ∧ IsHole (Y.image (hortonPoint d m)) A

theorem refute_unrestrictedHortonHole (d : ℕ) (hd : 1≤d) : ¬unrestrictedHortonHole d := by
  rintro ⟨N,bound⟩
  have size : N≤(Finset.univ.map (axisWords d N)).card := by
    simpa [BinaryWord] using (Nat.lt_two_pow_self (n:=N)).le
  have many : 2<2^(d+1) := by
    calc 2=2^1 := by norm_num
         _ < 2^(d+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  exact axisSlice_no_hole many (bound N _ size)

def printedUniversalHortonClaim : Prop := ∀ d : ℕ,1≤d → unrestrictedHortonHole d

theorem refute_printedUniversalHortonClaim : ¬printedUniversalHortonClaim :=
  fun h => refute_unrestrictedHortonHole 1 le_rfl (h 1 le_rfl)

end
end ConvexHoles
