import EmptyBoxes.Torus

namespace EmptyBoxes
open Finset
noncomputable section

/-- No larger ordinary interval fits after the same cut. An interval containing
the lift of an arc endpoint cannot be contained in the open circular arc. -/
theorem Arc.unwrap_maximal (a : Arc) (cut l h : ℝ) (hl : 0≤l) (lh : l<h) (hh : h≤1)
    (inside : ∀ y, l<y → y<h → a.Contains (y+cut)) :
    h-l ≤ a.len*a.retained (Int.fract (cut-a.start)) := by
  let s := Int.fract (cut-a.start)
  let m := ⌊cut-a.start⌋
  have s0 := Int.fract_nonneg (cut-a.start)
  have s1 := Int.fract_lt_one (cut-a.start)
  change 0≤s at s0
  change s<1 at s1
  have lift : s = cut-a.start-m := rfl
  obtain ⟨k,midlo,midhi⟩ := inside ((l+h)/2) (by linarith) (by linarith)
  have lbound : a.start-cut-k ≤ l := by
    by_contra! bad
    obtain ⟨q,lo,hi⟩ := inside (a.start-cut-k) bad (by linarith)
    have lo' : k < q := by exact_mod_cast (show (k:ℝ)<q by linarith)
    have hi' : q < k+1 := by exact_mod_cast (show (q:ℝ)<k+1 by linarith [a.le_one])
    omega
  have hbound : h ≤ a.start+a.len-cut-k := by
    by_contra! bad
    obtain ⟨q,lo,hi⟩ := inside (a.start+a.len-cut-k) (by linarith) bad
    have lo' : k < q+1 := by exact_mod_cast (show (k:ℝ)<q+1 by linarith [a.le_one])
    have hi' : q < k := by exact_mod_cast (show (q:ℝ)<k by linarith)
    omega
  change h-l ≤ a.len*a.retained s
  by_cases crossed : s < a.len
  · rw [Arc.retained,if_pos crossed]
    by_cases which : 0 ≤ m+k
    · have pos : (0:ℝ) ≤ (m:ℝ)+k := by exact_mod_cast which
      apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) a.pos.le)
      have eq : a.len*(1-s/a.len) = a.len-s := by field_simp [a.pos.ne']
      rw [eq]; linarith
    · have neg : (m:ℝ)+k ≤ -1 := by exact_mod_cast (show m+k ≤ -1 by omega)
      apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) a.pos.le)
      rw [mul_div_cancel₀ _ a.pos.ne']
      linarith
  · rw [Arc.retained,if_neg crossed,mul_one]
    linarith

/-- The volume calculated by unwrapping the coordinates is the maximum
among ordinary boxes inside the shifted toroidal box. -/
theorem TorusBox.unwrap_maximal {d : ℕ} (B : TorusBox d) (cut : ℝ) (b : Box d) (unit : b.InUnit)
    (inside : ∀ y, b.Contains y → B.Contains (fun i => Int.fract (y i+cut))) :
    b.vol ≤ B.vol*Real.exp (∑ i, (B i).loss cut) := by
  have means (i : Fin d) : b.lo i < (b.lo i+b.hi i)/2 ∧ (b.lo i+b.hi i)/2 < b.hi i :=
    ⟨by linarith [(unit i).2.1],by linarith [(unit i).2.1]⟩
  have cap (i : Fin d) := (B i).unwrap_maximal cut (b.lo i) (b.hi i) (unit i).1
    (unit i).2.1 (unit i).2.2 (fun y ly yh => by
      let p (j : Fin d) := if j=i then y else (b.lo j+b.hi j)/2
      have hp : b.Contains p := by
        intro j
        by_cases eq : j=i
        · subst j; simpa [p] using And.intro ly yh
        · simpa [p,eq] using means j
      simpa [p] using ((B i).contains_fract _).mp (inside p hp i))
  rw [Box.vol,TorusBox.vol,Real.exp_sum,←prod_mul_distrib]
  apply prod_le_prod (fun i _ => (sub_nonneg.mpr (unit i).2.1.le))
  intro i _
  rw [Arc.loss,Real.exp_log (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) ((B i).retained_half _))]
  exact cap i

end
end EmptyBoxes
