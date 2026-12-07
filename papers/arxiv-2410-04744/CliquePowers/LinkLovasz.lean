import CliquePowers.OrderedProfile
import CliquePowers.LinkScalar

namespace CliquePowers

open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Lovász bound used in Appendix A: a t-uniform family is bounded by the
interpolated binomial coefficient whenever all its r-faces lie in a given family. -/
theorem lovasz_link_bound {A E : Finset (Finset V)} {r t : ℕ} {a : ℝ}
    (hr : 0<r) (ht : r≤t) (ha : (t:ℝ)≤a) (uniform : Uniform A t)
    (closed : ∀ S∈A, S.powersetCard r ⊆ E) (hE : realChoose a r=E.card) :
    (A.card : ℝ) ≤ realChoose a t := by
  have hpos : 0 < falling a t := by
    apply prod_pos
    intro i hi
    have e : (i:ℝ)<t := by exact_mod_cast mem_range.mp hi
    linarith
  by_cases hne : A.Nonempty
  · have ne := Ordered.inhabited hne uniform
    have cap := Ordered.prefix_block_card_le ne r ht E closed
    rw [←hE,realChoose] at cap
    have hprefix : ∏ i ∈ range r, Ordered.profile ne i ≤ falling a r := by
      simpa [profileBlock,mul_div_cancel₀, Nat.factorial_ne_zero] using cap
    have htotal := lovasz_product hr ht ha (fun i _ => (by norm_num : (0:ℝ)<1).trans_le
      (Ordered.profile_one_le ne i)) (Ordered.profile_step ne) hprefix
    have hfull : ∏ i ∈ range t, Ordered.profile ne i = (t.factorial:ℝ)*A.card := by
      simpa [profileBlock] using Ordered.profile_product ne uniform
    rw [hfull] at htotal
    rw [realChoose,le_div_iff₀ (by positivity)]
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hne,card_empty,Nat.cast_zero]
    exact div_nonneg hpos.le (by positivity)

end
end CliquePowers
