import TightJoints.ScaledMass

namespace TightJoints.Mass
open Finset Filter
open scoped Topology Classical
noncomputable section
variable {P L : Type*} [Fintype P] [Fintype L]

/-- At scale zero the remaining weight on a class goes to its outside
points, unless the whole class was scaled together. -/
def dominant (N U : Finset P) : Finset P :=
  if N⊆U then N else N.filter (·∉U)

omit [Fintype P] in
theorem dominant_live (N U : Finset P) (h : N.Nonempty) : (dominant N U).Nonempty := by
  by_cases sub : N⊆U
  · simpa [dominant,sub] using h
  · simpa [dominant,sub,filter_nonempty_iff] using not_subset.mp sub

omit [Fintype P] in
theorem share_limit (N U : Finset P) (z : P → ℝ) (hp : ∀ p,0<z p) (p : P) :
    Tendsto (fun r => share N (GapEnergy.scaled U z r) p) (𝓝[>] 0)
      (𝓝 (share (dominant N U) z p)) := by
  by_cases sub : N⊆U
  · simp only [dominant,if_pos sub]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have scale : (∑ q∈N,GapEnergy.scaled U z r q)=r*∑ q∈N,z q := by
      rw [mul_sum]
      exact sum_congr rfl fun q hq => if_pos (sub hq)
    by_cases mem : p∈N
    · simp only [share,if_pos mem,scale]
      simp only [GapEnergy.scaled,if_pos (sub mem)]
      exact (mul_div_mul_left (z p) (∑ q∈N,z q) (ne_of_gt (show 0<r from hr))).symm
    · simp only [share,if_neg mem]
  · let A := N.filter (·∉U)
    have ne : A.Nonempty := filter_nonempty_iff.mpr (not_subset.mp sub)
    have positive := mass_pos z hp ne
    let α := innerMass N U z
    let β := outerMass N U z
    have idlim : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have denom : Tendsto (fun r : ℝ => r*α+β) (𝓝[>] 0) (𝓝 β) := by
      simpa using (idlim.mul_const α).add_const β
    have nz : β≠0 := positive.ne'
    have eqD : dominant N U=A := if_neg sub
    by_cases mem : p∈N
    · by_cases inside : p∈U
      · have h := (idlim.mul_const (z p)).div denom nz
        simp only [share,scaled_sum,eqD,A,mem_filter,mem,inside,not_true_eq_false,and_false,if_false,if_true]
        simp only [GapEnergy.scaled,if_pos inside]
        simp only [zero_mul,zero_div] at h
        exact h
      · have h := (tendsto_const_nhds (x:=z p)).div denom nz
        simp only [share,scaled_sum,eqD,A,mem_filter,mem,inside,not_false_eq_true,and_self,if_true]
        simp only [GapEnergy.scaled,if_neg inside]
        exact h
    · have absent : p∉A := fun h => mem (mem_filter.mp h).1
      simp only [share,if_neg mem,eqD,if_neg absent]
      exact tendsto_const_nhds

omit [Fintype P] in
theorem score_limit (N : L → Finset P) (U : Finset P) (w : L → ℝ)
    (z : P → ℝ) (hp : ∀ p,0<z p) (p : P) :
    Tendsto (fun r => score N w (GapEnergy.scaled U z r) p) (𝓝[>] 0)
      (𝓝 (score (fun l => dominant (N l) U) w z p)) :=
  tendsto_finsetSum _ fun l _ => (share_limit (N l) U z hp p).const_mul _

/-- At scale zero every touched class gives its entire weight to the
complement of U. All other classes give their entire weight to U. -/
theorem cut_sum (N : L → Finset P) (live : ∀ l,(N l).Nonempty)
    (U : Finset P) (w : L → ℝ) (z : P → ℝ) (hp : ∀ p,0<z p) :
    (∑ p∈Uᶜ, score (fun l => dominant (N l) U) w z p) =
      ∑ l∈KKEntropy.Joints.Balance.touched N Uᶜ,w l := by
  have col (l : L) : (∑ p∈Uᶜ, share (dominant (N l) U) z p) =
      if l∈KKEntropy.Joints.Balance.touched N Uᶜ then 1 else 0 := by
    have touched : l∈KKEntropy.Joints.Balance.touched N Uᶜ ↔ ¬ N l⊆U := by
      simp only [KKEntropy.Joints.Balance.touched,mem_filter,mem_univ,true_and,mem_compl]
      exact ⟨fun ⟨p,away,mem⟩ inc => away (inc mem),fun h => by
        obtain ⟨p,mem,away⟩ := not_subset.mp h
        exact ⟨p,away,mem⟩⟩
    by_cases sub : N l⊆U
    · rw [if_neg (fun h => touched.mp h sub)]
      apply sum_eq_zero
      intro p hp
      exact if_neg (by simpa only [dominant,if_pos sub] using
        (fun h => (mem_compl.mp hp) (sub h) : p∉N l))
    · rw [if_pos (touched.mpr sub),←sum_share (dominant (N l) U) (dominant_live _ _ (live l)) z hp]
      apply sum_subset (subset_univ _)
      intro p _ h
      exact if_neg (by
        rw [dominant,if_neg sub,mem_filter]
        exact fun pair => h (mem_compl.mpr pair.2))
  simp only [score,sum_comm (s:=Uᶜ) (t:=univ),←mul_sum,col,mul_ite,mul_one,mul_zero,←sum_filter,
    filter_mem_eq_inter,univ_inter]

end
end TightJoints.Mass
