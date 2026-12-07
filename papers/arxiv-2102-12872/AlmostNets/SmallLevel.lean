import AlmostNets.Basic

namespace AlmostNets
open Finset
noncomputable section
open scoped Classical

theorem BasicBox.level_one {q d : ℕ} (B : BasicBox q d) (h : B.level = 1) :
    ∃ i, B.depth i = 1 ∧ ∀ j, j ≠ i → B.depth j = 0 := by
  classical
  have pos : ∃ i, B.depth i ≠ 0 := by
    by_contra! hall
    simp [BasicBox.level,hall] at h
  obtain ⟨i,hi⟩ := pos
  have s := Finset.sum_erase_add Finset.univ B.depth (Finset.mem_univ i)
  change (∑ j, B.depth j) = 1 at h
  have z : ∑ j ∈ Finset.univ.erase i, B.depth j = 0 := by omega
  refine ⟨i,by omega,fun j hji ↦ ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp z j
    (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩)

def diagonalPoint (q d : ℕ) (hq : 0 < q) : Fin q ↪ Point (d+1) where
  toFun a := fun _ ↦ (a : ℝ)/(q : ℝ)
  inj' := by
    intro a b he
    have e := congrFun he (0 : Fin (d+1))
    have hn : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    exact Fin.ext (by exact_mod_cast (div_left_inj' hn).mp e)

def diagonalNet (q d : ℕ) (hq : 0 < q) : Finset (Point (d+1)) :=
  Finset.univ.map (diagonalPoint q d hq)

theorem diagonal_exact_net (q d : ℕ) (hq : 2 ≤ q) :
    IsAlmostNet q 1 1 0 (diagonalNet q d (by omega)) := by
  classical
  let hpos : 0 < q := by omega
  have qpos : 0 < (q : ℝ) := by exact_mod_cast hpos
  refine (exact_net_iff _ _).mpr ⟨?_,?_,?_⟩
  · intro x hx i
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    change (a : ℝ)/(q : ℝ) ∈ Set.Icc 0 1
    refine ⟨div_nonneg (by positivity) qpos.le, (div_le_one qpos).mpr ?_⟩
    exact_mod_cast a.isLt.le
  · simp [diagonalNet]
  · intro B hn
    obtain ⟨i,hi,hz⟩ := B.level_one hn
    let b : Fin q := ⟨(B.address i).val,by simpa [hi] using (B.address i).isLt⟩
    have mem (a : Fin q) : diagonalPoint q d hpos a ∈ B.carrier ↔ a = b := by
      constructor
      · intro ha
        have low := (ha i).1
        have high := (ha i).2
        change (B.address i : ℝ)/(q : ℝ)^B.depth i ≤ (a : ℝ)/(q : ℝ) at low
        change (a : ℝ)/(q : ℝ) < ((B.address i : ℝ)+1)/(q : ℝ)^B.depth i at high
        simp only [hi,pow_one,div_le_div_iff_of_pos_right qpos] at low
        simp only [hi,pow_one,div_lt_div_iff_of_pos_right qpos] at high
        have h₁ : (B.address i).val ≤ a.val := by exact_mod_cast low
        have h₂ : a.val < (B.address i).val+1 := by exact_mod_cast high
        exact Fin.ext (by change a.val = (B.address i).val; omega)
      · rintro rfl j
        change (B.address j : ℝ)/(q : ℝ)^B.depth j ≤ (b : ℝ)/q ∧
          (b : ℝ)/q < ((B.address j : ℝ)+1)/(q : ℝ)^B.depth j
        by_cases h : j=i
        · subst j
          simp [hi,b,div_lt_div_iff_of_pos_right qpos]
        · have z := hz j h
          have az : (B.address j).val = 0 := by
            have ab := (B.address j).isLt
            simpa [z] using (Nat.lt_one_iff.mp (by simpa [z] using ab) : _ = 0)
          simp only [z,pow_zero,div_one,az,Nat.cast_zero,zero_add]
          exact ⟨div_nonneg (by positivity) qpos.le,(div_lt_one qpos).mpr (by exact_mod_cast b.isLt)⟩
    have sf : Finset.univ.filter (fun a : Fin q ↦ diagonalPoint q d hpos a ∈ B.carrier) =
        {b} := by ext a; simp [mem]
    simp only [BasicBox.count,diagonalNet,Finset.filter_map,Function.comp_def]
    simp [sf]

end
end AlmostNets
