import NearlyEven.Instance

namespace NearlyEven.Instance
open Finset EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {p : ℝ} {n : ℕ} (J : Instance V p n)

theorem mass_lower (ω : Coord V → Bit) :
    min p (1-p)^((n^2+n).choose 2 + (n^2+n)) ≤ J.law.mass ω := by
  let q := min p (1-p)
  have qp : 0≤q := le_min J.p_nonneg (sub_nonneg.mpr J.p_le_one)
  have qu : q≤1 := (min_le_left ..).trans J.p_le_one
  have cap : Fintype.card (Coord V) ≤ (n^2+n).choose 2 + (n^2+n) := by
    change Fintype.card (Pair V ⊕ V) ≤ _
    rw [Fintype.card_sum,show Fintype.card (Pair V)=(Fintype.card V).choose 2 from Sym2.card_subtype_not_diag]
    exact Nat.add_le_add (Nat.choose_le_choose _ J.card_vertices) J.card_vertices
  calc
    _ ≤ q^(Fintype.card (Coord V)) := pow_le_pow_of_le_one qp qu cap
    _ = ∏ _i : Coord V,q := by simp
    _ ≤ _ := by
      change (∏ _i : Coord V,q) ≤ ∏ i,bitMass (J.rates i) (ω i)
      apply prod_le_prod (fun _ _=>qp)
      intro i _
      rcases i with e | w
      · unfold bitMass
        split <;> first | exact min_le_left .. | exact min_le_right ..
      · change q ≤ bitMass (J.rate w) _
        unfold bitMass
        split
        · have hi := J.high w
          dsimp [q]; rcases le_total p (1-p) with h|h <;> simp [h] at * <;> linarith
        · exact J.low _

theorem failure_le_of_success {ω : Coord V → Bit} (h : ¬J.fails ω) :
    J.failureProbability ≤ 1 - min p (1-p)^((n^2+n).choose 2 + (n^2+n)) := by
  have eq : J.failureProbability + J.law.mass ω ≤ 1 := by
    change (∑ x,if J.fails x then J.law.mass x else 0) + J.law.mass ω ≤ 1
    rw [←J.law.total,←sum_erase_add univ _ (mem_univ ω),if_neg h,add_zero]
    conv_rhs => rw [←sum_erase_add univ _ (mem_univ ω)]
    apply add_le_add_left
    apply sum_le_sum
    intro x _
    split <;> first | exact le_rfl | exact J.law.nonneg _
  linarith [J.mass_lower ω]

end
end NearlyEven.Instance
