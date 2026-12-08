import KKEntropy.Joints.LineCount

namespace TightJoints.Structural
open KKEntropy.Joints CliquePowers Finset
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Fintype L] {d : ℕ} (C : Configuration K P L d)

/-- Simultaneous equality in the two real binomial counts of Section 4.2. -/
structure Tight (C : Configuration K P L d) (M : ℝ) : Prop where
  range : (d:ℝ)≤M
  points : (Fintype.card P:ℝ)=realChoose M d
  lines : (Fintype.card L:ℝ)=realChoose M (d-1)

variable {C}

theorem Tight.points_pos {M : ℝ} (tight : Tight C M) : 0<Fintype.card P := by
  apply (Nat.cast_pos (α := ℝ)).mp
  rw [tight.points]
  exact realChoose_positive (by linarith [tight.range])

theorem Tight.lines_pos {M : ℝ} (tight : Tight C M) (hd : 0<d) : 0<Fintype.card L := by
  haveI : Nonempty P := Fintype.card_pos_iff.mp tight.points_pos
  haveI : Nonempty L := ⟨C.pick (Classical.arbitrary P) ⟨0,hd⟩⟩
  exact Fintype.card_pos

theorem Tight.ratio {M : ℝ} (tight : Tight C M) (hd : 0<d) :
    (d:ℝ)*((Fintype.card P:ℝ)/Fintype.card L)=M-d+1 := by
  have eq := tight.lines
  rw [choose_ratio hd tight.range,←tight.points,eq_div_iff (by linarith [tight.range] : M-d+1≠0)] at eq
  rw [←mul_div_assoc,div_eq_iff (Nat.cast_ne_zero.mpr (tight.lines_pos hd).ne'),←eq,mul_comm]

/-- Equality precludes unused lines, by applying the sharp line theorem to
the same points with exactly their marked lines. -/
theorem Tight.used {M : ℝ} (tight : Tight C M) (hd : 0<d) : C.linesOn univ=univ := by
  have h := sharp_lines (C.induced univ) hd tight.range (by simpa using tight.points)
  rw [←tight.lines,Fintype.card_coe] at h
  exact eq_univ_of_card _ (le_antisymm (card_le_univ _) (Nat.cast_le.mp h))

/-- A proper nonempty subset of j points has parameter y<M. Applying the sharp
bound to its induced configuration gives a strictly smaller point-line ratio. -/
theorem Tight.critical {M : ℝ} (tight : Tight C M) (hd : 0<d) : C.Critical := by
  intro S ne proper
  have lt : S.card<Fintype.card P := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,proper⟩)
  have linepos : 0<(C.linesOn S).card := (C.linesOn_nonempty hd ne).card_pos
  obtain ⟨y,hy,hcount⟩ := link_interpolation (k := d) (h := d) hd le_rfl
    (show d.choose d≤S.card by rw [Nat.choose_self]; exact ne.card_pos)
  have sm : y<M := by
    by_contra! h
    have le := (realChoose_strictMono d hd).monotoneOn (show M∈Set.Ioi ((d:ℝ)-1) by
      change _<M; linarith [tight.range]) (show y∈Set.Ioi ((d:ℝ)-1) by change _<y; linarith) h
    rw [←tight.points,hcount] at le
    exact (not_lt_of_ge (Nat.cast_le.mp le)) lt
  have localBound := sharp_lines (C.induced S) hd hy (by simpa using hcount.symm)
  rw [choose_ratio hd hy,hcount,div_le_iff₀ (by linarith : 0<y-d+1),Fintype.card_coe] at localBound
  have lp : 0<((C.linesOn S).card:ℝ) := Nat.cast_pos.mpr linepos
  have less : (d:ℝ)*((S.card:ℝ)/(C.linesOn S).card)<(d:ℝ)*((Fintype.card P:ℝ)/Fintype.card L) := by
    rw [tight.ratio hd,←mul_div_assoc]
    apply lt_of_le_of_lt ((div_le_iff₀ lp).mpr (by simpa only [mul_comm ((C.linesOn S).card:ℝ)] using localBound))
    linarith only [sm]
  have res := (div_lt_div_iff₀ lp (Nat.cast_pos.mpr (tight.lines_pos hd))).mp
    (lt_of_mul_lt_mul_left less (Nat.cast_nonneg _))
  simpa only [mul_comm (C.linesOn S).card] using (show S.card*Fintype.card L <
    Fintype.card P*(C.linesOn S).card by exact_mod_cast res)

/-- Every nontrivial partition of the points is crossed by a marked line.
This is connectedness of the incidence hypergraph in Lemma 4.3. -/
theorem Tight.connected {M : ℝ} (tight : Tight C M) (hd : 0<d) (S : Finset P)
    (ne : S.Nonempty) (proper : S≠univ) :
    ∃ l, l∈C.linesOn S ∧ l∈C.linesOn Sᶜ := by
  classical
  by_contra! disj
  have dis : Disjoint (C.linesOn S) (C.linesOn Sᶜ) := disjoint_left.mpr disj
  have count := card_le_univ (C.linesOn S ∪ C.linesOn Sᶜ)
  rw [card_union_of_disjoint dis] at count
  have a := tight.critical hd S ne proper
  have b := tight.critical hd Sᶜ (nonempty_iff_ne_empty.mpr fun h => proper ((compl_eq_empty_iff S).mp h))
    ((compl_ne_univ_iff_nonempty S).mpr ne)
  have both := Nat.add_lt_add a b
  rw [←Nat.add_mul,←Nat.add_mul,card_add_card_compl] at both
  exact (not_lt_of_ge (Nat.mul_le_mul_right (Fintype.card P) count)) (by simpa only [Nat.mul_comm (Fintype.card P)] using both)

end
end TightJoints.Structural
