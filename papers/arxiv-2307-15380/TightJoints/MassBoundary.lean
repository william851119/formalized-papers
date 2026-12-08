import TightJoints.CriticalLimits

namespace TightJoints.Mass
open Finset Filter
open scoped Topology Classical
noncomputable section
variable {P L : Type*} [Fintype P] [Fintype L]

omit [Fintype P] in
theorem share_on (N B : Finset P) (z : P → ℝ) :
    (∑ p∈B,share N z p) = (∑ p∈B.filter (·∈N),z p)/(∑ p∈N,z p) := by
  simp only [share,←sum_filter,div_eq_mul_inv,←sum_mul]

/-- When positive priorities converge to a nonnegative vector, every
incidence class meeting its positive support gives that support all of
its weight in the limit. Classes missing the support contribute zero. -/
theorem support_limit (N : L → Finset P) (w : L → ℝ)
    (z : ℕ → P → ℝ) (y : P → ℝ) (ypos : ∀ p,0≤y p)
    (lim : ∀ p, Tendsto (fun n => z n p) atTop (𝓝 (y p))) :
    let B := univ.filter (fun p => 0<y p)
    Tendsto (fun n => ∑ p∈B, score N w (z n) p) atTop
      (𝓝 (∑ l∈KKEntropy.Joints.Balance.touched N B,w l)) := by
  classical
  intro B
  let T := KKEntropy.Joints.Balance.touched N B
  have cls (l : L) : Tendsto (fun n => ∑ p∈B,share (N l) (z n) p) atTop
      (𝓝 (if l∈T then (1:ℝ) else 0)) := by
    have ht : l∈T ↔ (B.filter (·∈N l)).Nonempty := by
      simp [T,KKEntropy.Joints.Balance.touched,Finset.filter_nonempty_iff]
    by_cases inT : l∈T
    · obtain ⟨p,hp⟩ := ht.mp inT
      obtain ⟨pb,pn⟩ := mem_filter.mp hp
      have pos : 0<∑ q∈N l,y q := lt_of_lt_of_le (mem_filter.mp pb).2
        (single_le_sum (fun q _ => ypos q) pn)
      have id : (∑ q∈B.filter (·∈N l),y q)=∑ q∈N l,y q := by
        apply sum_subset (fun q h => (mem_filter.mp h).2)
        intro q hq absent
        have notpos : ¬0<y q := fun h => absent (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,hq⟩)
        exact le_antisymm (le_of_not_gt notpos) (ypos q)
      have h := (tendsto_finsetSum (B.filter (·∈N l)) (fun q _ => lim q)).div
        (tendsto_finsetSum (N l) (fun q _ => lim q)) pos.ne'
      simp only [share_on,if_pos inT]
      rw [id,div_self pos.ne'] at h
      convert h using 1
      funext n
      simp only [Pi.div_apply]
    · have empty := not_nonempty_iff_eq_empty.mp (fun h => inT (ht.mpr h))
      simp only [share_on,empty,sum_empty,zero_div,if_neg inT]
      exact tendsto_const_nhds
  have joint := tendsto_finsetSum (univ:Finset L) (fun l _ => (cls l).const_mul (w l))
  simpa only [score,sum_comm (s:=B) (t:=univ),←mul_sum,mul_ite,mul_one,mul_zero,
    ←sum_filter,filter_mem_eq_inter,univ_inter,T] using joint

theorem limit_positive (N : L → Finset P) (w : L → ℝ) (μ : ℝ)
    (cuts : ∀ T : Finset P, T.Nonempty → T≠univ →
      μ*T.card < ∑ l∈KKEntropy.Joints.Balance.touched N T,w l)
    (z : ℕ → P → ℝ) (y : P → ℝ) (nonneg : ∀ p,0≤y p)
    (active : ∃ p,0<y p) (lim : ∀ p, Tendsto (fun n => z n p) atTop (𝓝 (y p)))
    (balanced : ∀ p, Tendsto (fun n => score N w (z n) p) atTop (𝓝 μ)) :
    ∀ p,0<y p := by
  classical
  let B := univ.filter (fun p => 0<y p)
  have h := support_limit N w z y nonneg lim
  have h' := tendsto_finsetSum B (fun p _ => balanced p)
  have eq : (∑ l∈KKEntropy.Joints.Balance.touched N B,w l)=μ*B.card := by
    simpa only [sum_const,nsmul_eq_mul,mul_comm μ] using tendsto_nhds_unique h h'
  have ne : B.Nonempty := by simpa [B,filter_nonempty_iff] using active
  have full : B=univ := by
    by_contra proper
    exact (cuts B ne proper).ne eq.symm
  intro p
  exact (mem_filter.mp (show p∈B from full ▸ mem_univ p)).2

end
end TightJoints.Mass
