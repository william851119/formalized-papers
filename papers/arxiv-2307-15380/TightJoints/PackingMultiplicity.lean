import TightJoints.EntropyMultiplicity

namespace TightJoints.Multiplicity
open Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] (G : Finset (Finset V)) [Nonempty G]

private def lawOn (M : Finset G) (e : G) : ℝ := if e∈M then (M.card:ℝ)⁻¹ else 0

omit [Nonempty G] [Fintype V] in
private theorem lawOn_prob (M : Finset G) (live : M.Nonempty) : lawOn G M ∈ stdSimplex ℝ G := by
  constructor
  · intro e; simp only [lawOn]; split <;> positivity
  · simp only [lawOn,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr live.card_pos.ne')

omit [Nonempty G] [Fintype V] in
private theorem packing_marginal (M : Finset G)
    (disjoint : (M : Set G).Pairwise fun e f => Disjoint e.val f.val) (v : V) :
    marginal G (lawOn G M) v=0 ∨ marginal G (lawOn G M) v=(M.card:ℝ)⁻¹ := by
  by_cases exists_edge : ∃ e∈M,v∈e.val
  · obtain ⟨e,he,hit⟩ := exists_edge
    right
    unfold marginal
    rw [sum_eq_single e]
    · simp [hit,lawOn,he]
    · intro f _ ne
      by_cases mem : f∈M
      · have avoid : v∉f.val := fun hf => (Finset.disjoint_left.mp (disjoint he mem ne.symm)) hit hf
        simp [avoid]
      · simp [lawOn,mem]
    · simp
  · left
    apply sum_eq_zero
    intro e _
    by_cases inM : e∈M
    · have absent : v∉e.val := fun h => exists_edge ⟨e,inM,h⟩
      simp [absent]
    · simp [lawOn,inM]

/-- The first inequality of Proposition 6.5. The uniform distribution on a
packing contributes its cardinality to the maximum in Definition 6.4. -/
theorem packing_le_entropyMultiplicity (s : ℕ) (positive : 0<s) (uniform : ∀ e : G,e.val.card=s) :
    (packingNumber G:ℝ)≤entropyMultiplicity G s := by
  classical
  have live : (packings G).Nonempty := by refine ⟨∅,?_⟩; simp [packings]
  obtain ⟨M,hM,big⟩ := exists_max_image (packings G) card live
  have size : packingNumber G=M.card := le_antisymm (Finset.sup_le big) (le_sup (f:=card) hM)
  rw [size]
  by_cases pos : M.Nonempty
  · let μ := lawOn G M
    have prob := lawOn_prob G M pos
    have disjoint := (mem_filter.mp hM).2
    have term (v : V) : negMulLog (marginal G μ v) = marginal G μ v * log (M.card:ℝ) := by
      rcases packing_marginal G M disjoint v with h|h
      · simp [μ,h,negMulLog_def]
      · simp [μ,h,negMulLog_def,Real.log_inv]
    have eq : value G s μ = (M.card:ℝ) := by
      have total : (∑ v,marginal G μ v)=(s:ℝ) := marginal_total G s uniform prob
      have sn : (s:ℝ)≠0 := Nat.cast_ne_zero.mpr positive.ne'
      simp only [value,term,←sum_mul,total,mul_div_cancel_left₀ _ sn,Real.exp_log (Nat.cast_pos.mpr pos.card_pos)]
    exact eq ▸ value_le G s prob
  · rw [not_nonempty_iff_eq_empty.mp pos,card_empty,Nat.cast_zero]
    exact (exp_pos _).le

end
end TightJoints.Multiplicity
