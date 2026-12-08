import TightJoints.SupportComponents

namespace TightJoints.Multiplicity
open Finset Real Support
open scoped Classical
noncomputable section
variable {I V P : Type*} [Fintype I] [Fintype V] [Fintype P]

/-- The geometric allocation supplied by the polynomial dimension argument
on a connected component of the positive marginals. -/
structure Allocation (w : P→V→ℝ) (ω : P→ℝ) (deg : V→ℝ) (κ : ℝ) where
  b : P→V→ℝ
  nonneg : ∀ p v,0≤b p v
  support : ∀ p v,w p v=0 → b p v=0
  budget : ∀ v,∑ p,b p v≤deg v
  W : ℝ
  positive : 0<W
  balanced : ∀ p,ω p*W≤∏ v,(b p v)^(w p v)
  dimension : κ≤(∑ p,ω p)*W

/-- Global entropy estimate from the component allocations. An unused
variety has no cost in the component, even when it passes through its points. -/
theorem bound_from_allocations (d s : ℕ) (large : 1<s) (k m : I→ℕ) (mp : ∀ i,0<m i)
    (arity : ∑ i,m i=s) (kind : V→I) (deg : V→ℝ) (pos : ∀ v,0<deg v) (w : P→V→ℝ)
    (ν : P→ℝ) (np : ∀ p,0<ν p) (wp : ∀ p v,0≤w p v)
    (ws : ∀ p,∑ v,w p v=s) (mass : ∀ p i,∑ v∈univ.filter (kind ·=i),w p v=m i)
    (entropy : ∀ p,ν p=∏ v,w p v^(-w p v/(s:ℝ)))
    (alloc : ∀ c : Component w,Nonempty (Allocation (fun p : Member w c => w p.val)
      (fun p=>jointWeight s (ν p.val)) deg ((∏ i,((k i).factorial:ℝ)^(m i))/(d.factorial:ℝ)))) :
    (∑ p,jointWeight s (ν p)) ≤ sharpConstant d s k m *
      (∏ i,(∑ v∈univ.filter (kind ·=i),deg v)^(m i))^(((s:ℝ)-1)⁻¹) := by
  classical
  have cpos := (sharpConstant_pos d s k m mp).le
  have dp (i) : 0≤∑ v∈univ.filter (kind ·=i),deg v := sum_nonneg fun v _ => (pos v).le
  cases isEmpty_or_nonempty P with
  | inl h =>
    simp only [sum_of_isEmpty]
    exact mul_nonneg cpos (rpow_nonneg (prod_nonneg fun i _=>pow_nonneg (dp i) _) _)
  | inr h =>
    let p₀ := Classical.arbitrary P
    have positiveMass (p i) : 0<∑ v∈univ.filter (kind ·=i),w p v := by
      rw [mass]; exact Nat.cast_pos.mpr (mp i)
    have cp := classDegree_pos w kind deg pos positiveMass
    have total (i) : 0<∑ v∈univ.filter (kind ·=i),deg v := by
      have one := single_le_sum (f:=fun c=>classDegree w kind deg c i)
        (fun c _=>(cp c i).le) (mem_univ (part w p₀))
      exact (cp _ i).trans_le (one.trans (classBudget w kind deg (fun v=>(pos v).le) i))
    rw [←sum_parts w (fun p=>jointWeight s (ν p))]
    apply component_bound s large m arity _ cpos _ total (classDegree w kind deg)
      (fun c i=>(cp c i).le) (classBudget w kind deg (fun v=>(pos v).le))
    intro c
    obtain ⟨A⟩ := alloc c
    apply connected_constant d s large k m mp arity kind (localDegree w deg c) _ (cp c)
      (fun _=>rfl) (fun p : Member w c => w p.val) A.b (fun p=>ν p.val)
      (fun p=>np p.val) (fun p=>wp p.val) A.nonneg (fun p=>ws p.val) (fun p=>mass p.val)
      (fun p=>entropy p.val) A.W A.positive A.balanced A.dimension
    intro v
    by_cases activeAt : active w c v
    · simpa [localDegree,activeAt] using A.budget v
    · have zero (p : Member w c) : A.b p v=0 :=
        A.support p v (le_antisymm (le_of_not_gt (fun h => activeAt ⟨p,h⟩)) (wp p.val v))
      simp [localDegree,activeAt,zero]

end
end TightJoints.Multiplicity
