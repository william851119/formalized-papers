import SmallVC.UpperStableCases
import SmallVC.SingletonCount

namespace SmallVC
open Finset SingletonCount
open scoped Classical
noncomputable section

/-- Theorem 5.2. A family with uniform singleton witnesses either has a
common vertex or stays below the full star by a constant times n^(d−1). -/
theorem theorem5_2 (d : ℕ) (hd : 2≤d) :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n : ℕ, N≤n →
      ∀ F : Finset (Finset (Fin n)), Uniform F (d+1) → UniformWitness F 1 →
      ((∃ z, ∀ X∈F, z∈X) ∧ F.card ≤ (n-1).choose d) ∨
        (F.card:ℝ) ≤ (n-1).choose d - c*(n:ℝ)^(d-1) := by
  apply singleton_stability_cases d hd
  intro n F G b uniform witnesses bad closed nonstar misses
  have split := card_filter_add_card_filter_not (s:=F) (fun X => (X∩G).Nonempty)
  have complement : F.filter (fun X => ¬(X∩G).Nonempty) = F.filter (fun X => Disjoint X G) := by
    apply filter_congr
    intro X _
    simp [not_nonempty_iff_eq_empty,disjoint_iff_inter_eq_empty]
  rw [complement] at split
  change (hitFamily F G).card+_ = F.card at split
  apply good_case_bounds hd bad closed nonstar (t:=(hitFamily F G).card) (by omega)
    (claim5_6_one uniform bad closed)
  · intro distinct
    have := claim5_6_two hd uniform bad closed distinct
    omega
  · intro z hz unique extra
    obtain ⟨A,hA,away,absent⟩ := extra
    have := claim5_6_three hd uniform bad closed witnesses z hz unique hA away absent
    omega

end
end SmallVC
