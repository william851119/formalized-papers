import BrownErdosSos.NibbleEqualization

namespace BrownErdosSos.Nibble
open Finset
open scoped Classical
noncomputable section

/-- A bounded number of rounds suffices for the qualitative matching estimate.
The constants depend only on the accuracy, arities and normalized degree bounds. -/
theorem near_perfect (h k C : ℕ) {δ : ℝ} (δ0 : 0<δ) (δ1 : δ<1) :
    ∃ T D₀ : ℕ,0<D₀ ∧ ∀D≥D₀,∀{X I : Type*} [Fintype X] (H : Factors X I),
      DegreeBounds H h k C D → H.separated T → ∃ M,H.legal M ∧ (1-δ)*(H.edges.card:ℝ)≤D*M.card := by
  have inc := increment_pos δ0 h k C
  obtain ⟨t,big⟩ := exists_nat_gt ((1-δ)/increment δ h k C)
  let T := t+1
  have tp : 0<T := Nat.zero_lt_succ _
  have tp' : (0:ℝ)<T := by exact_mod_cast tp
  have enough : (1-δ)/(T:ℝ) ≤ increment δ h k C := by
    apply (div_le_iff₀ tp').mpr
    have cap := (div_lt_iff₀ inc).mp big
    dsimp [T]; push_cast; nlinarith
  refine ⟨T,4+T^2,by omega,?_⟩
  intro D large X I _ H bounds sep
  have D4 : 4≤D := by omega
  have dp : (0:ℝ)<D := by exact_mod_cast (show 0<D by omega)
  obtain ⟨Ω,marginal⟩ := equalized_run H bounds sep D4 (by omega) δ0 δ1 tp enough
  have legal (w : Finset (Coin X)) : H.legal (roll H w T) :=
    H.run_legal (fun i hi mode=>card_pos.mp (lt_of_lt_of_le (by decide : 0<2) (bounds.arity i hi mode).1)) _ _ T
  obtain ⟨tape,_,max⟩ := exists_max_image Ω.space.powerset (fun w=>(roll H w T).card)
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  refine ⟨roll H tape T,legal tape,?_⟩
  have expectation : ∑x∈H.edges,Ω.Pr (fun w=>x∈roll H w T)=
      ∑w∈Ω.space.powerset,weight Ω.space Ω.rate w*(roll H w T).card := by
    unfold Coins.Pr prob
    rw [sum_comm]
    apply sum_congr rfl
    intro w _
    have eq : H.edges.filter (·∈roll H w T)=roll H w T := by
      ext x; rw [mem_filter]; exact ⟨And.right,fun h=>⟨(legal w).1 h,h⟩⟩
    calc _ = ∑_x∈H.edges.filter (·∈roll H w T),weight Ω.space Ω.rate w := by
           rw [sum_filter]; apply sum_congr rfl; intro x _
           by_cases hit : x∈roll H w T <;> simp [hit]
         _ = _ := by simp [eq,mul_comm]
  have average : (H.edges.card:ℝ)*((1-δ)/D)≤(roll H tape T).card := by
    rw [sum_congr rfl marginal,sum_const,nsmul_eq_mul] at expectation
    rw [expectation]
    calc _ ≤ ∑w∈Ω.space.powerset,weight Ω.space Ω.rate w*(roll H tape T).card :=
           sum_le_sum (fun w hw=>mul_le_mul_of_nonneg_left (by exact_mod_cast max w hw)
             (weight_nonneg (fun c _=>Ω.valid c) (mem_powerset.mp hw)))
         _ = _ := by rw [←sum_mul,prob_total,one_mul]
  rw [←mul_div_assoc,div_le_iff₀ dp] at average
  linarith

end
end BrownErdosSos.Nibble
