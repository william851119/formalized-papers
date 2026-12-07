import SmallVC.UpperSingletonTheorem
import SmallVC.WitnessEndpoints

namespace SmallVC
open Finset Polynomial

/-- Theorem 1.6. The endpoint witness sizes hold throughout the range of
Conjecture 1.5. Only the singleton clause needs the additional threshold. -/
theorem theorem1_6 (d : ℕ) :
    ∃ N : ℕ, ∀ n, 2*(d+1)≤n → ∀ s≤d, ∀ F : Finset (Finset (Fin n)),
      Uniform F (d+1) → UniformWitness F s → (s=0 ∨ s=d ∨ (s=1 ∧ N≤n)) →
      F.card ≤ (n-1).choose d := by
  by_cases hd : 2≤d
  · obtain ⟨c,pos,N,stability⟩ := theorem5_2 d hd
    refine ⟨N,?_⟩
    intro n hn s hs F un wit cases
    rcases cases with zero|full|⟨rfl,large⟩
    · exact theorem1_6_endpoints hn un wit (.inl zero)
    · exact theorem1_6_endpoints hn un wit (.inr full)
    · rcases stability n large F un wit with star|gap
      · exact star.2
      · exact_mod_cast gap.trans (sub_le_self _ (mul_nonneg pos.le (by positivity)))
  · refine ⟨0,?_⟩
    intro n hn s hs F un wit _
    exact theorem1_6_endpoints hn un wit (by omega)

/-- Section 1.3. When d=2 the three verified witness sizes exhaust the range. -/
theorem theorem1_6_two :
    ∃ N : ℕ, ∀ n≥N, ∀ s≤2, ∀ F : Finset (Finset (Fin n)),
      Uniform F 3 → UniformWitness F s → F.card ≤ (n-1).choose 2 := by
  obtain ⟨N,all⟩ := theorem1_6 2
  refine ⟨max N 6,?_⟩
  intro n hn s hs F un wit
  exact all n (by omega) s hs F un wit (by omega)

/-- The equality observation after Theorem 1.6. In the singleton case
a family attaining the bound fills the entire star about its common point. -/
theorem singleton_extremizers (d : ℕ) (hd : 2≤d) :
    ∃ N : ℕ, ∀ n≥N, ∀ F : Finset (Finset (Fin n)),
      Uniform F (d+1) → UniformWitness F 1 → F.card=(n-1).choose d →
      ∃ a, F=fullStar a d := by
  obtain ⟨c,pos,N,stability⟩ := theorem5_2 d hd
  refine ⟨max N 1,?_⟩
  intro n hn F un wit size
  rcases stability n (by omega) F un wit with ⟨⟨a,common⟩,_⟩|gap
  · refine ⟨a,eq_of_subset_of_card_le (fun X hx =>
      mem_filter.mpr ⟨mem_layer.mpr (un X hx),common X hx⟩) ?_⟩
    rw [fullStar_card,Fintype.card_fin,size]
  · rw [size] at gap
    have positive : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have impossible := sub_lt_self ((n-1).choose d : ℝ) (mul_pos pos (pow_pos positive (d-1)))
    exact (not_lt_of_ge gap impossible).elim

end SmallVC
