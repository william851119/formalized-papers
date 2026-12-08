import TightJoints.SetTheory.ConstructionsGrowth
import TightJoints.SetTheory.ConstructionsColors
import TightJoints.Varieties.Consequences

namespace TightJoints.SetTheory
open Multiplicity Varieties Real Finset
open scoped Classical
noncomputable section
variable {r : ℕ} {k m : Fin r→ℕ}

private theorem limiting_ineq {S : Set ℝ} (live : S.Nonempty) (low : BddBelow S) (e : ℕ) (x y : ℝ)
    (all : ∀c∈S,x≤c^e*y) : x≤(sInf S)^e*y := by
  have closed : IsClosed {c : ℝ | x≤c^e*y} :=
    isClosed_le continuous_const ((continuous_id.pow e).mul continuous_const)
  exact (closure_minimal all closed) (csInf_mem_closure live low)

/-- The three infima in §7 are attained. Their ordering compares actual
optimal constants, using the independent variety upper bound. -/
theorem best_constants (large : 1<order m) (kp : ∀i,0<k i) (mp : ∀i,0<m i) :
    IsLeast {C | Admissible k m C} (genericConstant k m) ∧
    IsLeast {C | ProjectedAdmissible k m C} (projectedConstant k m) ∧
    IsLeast {C | GeometricAdmissible k m C} (geometricConstant k m) ∧
    genericConstant k m≤projectedConstant k m ∧ projectedConstant k m≤geometricConstant k m := by
  let C := sharpConstant (dimension k m) (order m) k m
  have dim : 0<dimension k m := (by omega : 0<order m).trans_le
    (sum_le_sum (fun i _=>Nat.le_mul_of_pos_left _ (kp i)))
  have g : GeometricAdmissible k m C := geometric_unweighted large kp mp
  have p := projected_of_geometric dim kp mp g
  have h := admissible_of_projected p
  have inf {S : Set ℝ} (l : C∈S) (pos : ∀c∈S,0≤c) : 0≤sInf S ∧ ∀x∈S,sInf S≤x :=
    ⟨le_csInf ⟨C,l⟩ pos,fun _ hx=>csInf_le ⟨0,pos⟩ hx⟩
  have h1 := inf (S:={c|Admissible k m c}) h (fun _ hc=>hc.1)
  have h2 := inf (S:={c|ProjectedAdmissible k m c}) p (fun _ hc=>hc.1)
  have h3 := inf (S:={c|GeometricAdmissible k m c}) g (fun _ hc=>hc.1)
  refine ⟨⟨⟨h1.1,?_⟩,fun x hx=>h1.2 x hx⟩,⟨⟨h2.1,?_⟩,fun x hx=>h2.2 x hx⟩,
    ⟨⟨h3.1,?_⟩,fun x hx=>h3.2 x hx⟩,constant_chain dim kp mp ⟨C,g⟩⟩
  · intro V _ J F sys
    exact limiting_ineq (S:={c|Admissible k m c}) ⟨C,h⟩ ⟨0,fun _ hc=>hc.1⟩ _ _ _
      (fun c hc=>hc.2 V J F sys)
  · intro δ V _ J F sys
    exact limiting_ineq (S:={c|ProjectedAdmissible k m c}) ⟨C,p⟩ ⟨0,fun _ hc=>hc.1⟩ _ _ _
      (fun c hc=>hc.2 δ V J F sys)
  · intro K _ P L _ _ point inj W color dims marks joint counts
    exact limiting_ineq (S:={c|GeometricAdmissible k m c}) ⟨C,g⟩ ⟨0,fun _ hc=>hc.1⟩ _ _ _
      (fun c hc=>hc.2 K P L point inj W color dims marks joint counts)

theorem section7_2 :
    Real.sqrt (2/7) ≤ genericConstant (r:=1) (fun _=>2) (fun _=>3) ∧
    genericConstant (r:=1) (fun _=>2) (fun _=>3) ≤ geometricConstant (r:=1) (fun _=>2) (fun _=>3) :=
  two_K4_constants ⟨_,geometric_unweighted (by decide) (by decide) (by decide)⟩

theorem section7_3_colored {k : ℕ} (hk : 0<k) :
    (2:ℝ)^((k:ℝ)/2) ≤ genericConstant (r:=3) (fun _ => k) (fun _=>1) ∧
    genericConstant (r:=3) (fun _ => k) (fun _=>1) ≤ geometricConstant (r:=3) (fun _ => k) (fun _=>1) ∧
    geometricConstant (r:=3) (fun _ => k) (fun _=>1) ≤ Real.sqrt (((3*k).factorial:ℝ)/(k.factorial:ℝ)^3) := by
  have h := geometric_unweighted (k:=fun _ : Fin 3=>k) (m:=fun _=>1) (by decide) (fun _=>hk) (by decide)
  obtain ⟨low,mid⟩ := K4.colored_constants hk ⟨_,h⟩
  have ub := csInf_le (s:={c | GeometricAdmissible (r:=3) (fun _=>k) (fun _=>1) c}) ⟨0,fun _ hc=>hc.1⟩ h
  refine ⟨low,mid,?_⟩
  rw [Real.sqrt_eq_rpow]
  norm_num [geometricConstant,sharpConstant,dimension,order,one_div] at ub ⊢
  exact ub

theorem section7_3_uncolored {k : ℕ} (hk : 0<k) :
    (2:ℝ)^((k:ℝ)/2)/(3*Real.sqrt 3) ≤ genericConstant (r:=1) (fun _ => k) (fun _=>3) ∧
    genericConstant (r:=1) (fun _ => k) (fun _=>3) ≤ geometricConstant (r:=1) (fun _ => k) (fun _=>3) :=
  K4.uncolored_constants hk ⟨_,geometric_unweighted (by decide) (fun _=>hk) (by decide)⟩

theorem section7_4_parity {r : ℕ} (hr : 2≤r) :
    (if Odd r then (2:ℝ)^r/(r+1) else (2:ℝ)^(r-1)/r)^(((r-1:ℕ):ℝ)⁻¹)≤
      genericConstant (r:=r) (fun _=>1) (fun _=>1) := by
  exact colored_lines_lower hr (best_constants (k:=fun _ : Fin r=>1) (m:=fun _=>1)
    (by simpa [order] using (by omega : 1<r)) (by intro; decide) (by intro; decide)).1.1

/-- The geometric three-class upper bound and the sharp packing-multiplicity
constant alongside the rainbow comparison on page 42. -/
theorem section7_4_geometric :
    geometricConstant (r:=3) (fun _=>1) (fun _=>1) ≤ Real.sqrt 6 ∧
    IsLeast {C | MultiplicityAdmissible (r:=3) (fun _=>1) (fun _=>1) false C} (Real.sqrt 6) := by
  have calcC : sharpConstant (dimension (r:=3) (fun _=>1) (fun _=>1)) (order (r:=3) (fun _=>1))
      (fun _ : Fin 3=>1) (fun _=>1)=Real.sqrt 6 := by
    rw [Real.sqrt_eq_rpow]
    norm_num [sharpConstant,dimension,order,Nat.factorial]
  have g := geometric_unweighted (k:=fun _ : Fin 3=>1) (m:=fun _=>1) (by decide) (by decide) (by decide)
  rw [calcC] at g
  exact ⟨csInf_le ⟨0,fun _ hc=>hc.1⟩ g,calcC ▸ theorem6_3 (by decide) (by decide) (by decide)⟩

end
end TightJoints.SetTheory
