import TightJoints.Varieties.BalancedCounts
import TightJoints.Varieties.WeightedSpanning

namespace TightJoints.Varieties.Incidences
open Curves Module Finset Filter Real TightJoints.Multiplicity
open scoped Classical Topology
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Nonempty P] [Fintype L] {d : ℕ}
variable {V : L→Variety K d} (C : Incidences V P)

/-- Take limits of the balanced integer jet allocations. The common
weighted score is positive, the finite Hilbert capacities converge to
the degrees, and the factorial constant is retained exactly. -/
theorem allocation (tag : P→ℕ) (ht : Function.Injective tag) (G : P→Finset (Finset L))
    (μ : ∀p,G p→ℝ) (prob : ∀p,μ p∈stdSimplex ℝ (G p))
    (joint : ∀p,∀e : G p,IsJoint V (C.point p) e.val)
    (ω : P→ℝ) (ωp : ∀p,0<ω p)
    (w : P→L→ℝ) (weights : ∀p,w p=marginal (G p) (μ p))
    (marked : ∀p l,p∈C.sites l ↔ 0<w p l) (conn : ConnectedSupport w)
    (M : ℕ) (mp : 0<M) (constant : ∀p,∀e : G p,0<μ p e → (∏l∈e.val,(V l).dim.factorial)=M) :
    ∃ (b : P→L→ℝ) (W : ℝ), 0<W ∧ (∀p l,0≤b p l) ∧
      (∀p l,w p l=0 → b p l=0) ∧ (∀l,(∑p,b p l)≤(V l).degree) ∧
      (∀p,ω p*W=∏l,(b p l)^(w p l)) ∧ (M:ℝ)/d.factorial≤(∑p,ω p)*W := by
  classical
  have wn (p l) : 0≤w p l := by rw [weights]; exact marginal_nonneg _ (prob p) l
  let ε (m : ℕ) : ℝ := 1/((m:ℝ)+1)
  have small (m) : 0<ε m := by dsimp [ε]; positivity
  let box := Set.Icc (0 : L→ℝ) (fun l => (V l).degree+1)
  have pick (m : ℕ) : ∃ n : ℕ,m≤n ∧ ∃a : P→ℤ, (∀p,C.normCount tag n a p∈box) ∧
      ∀p q,objective (w q) (ω q) (C.normCount tag n a q)≤
        objective (w p) (ω p) (C.normCount tag n a p)+(Fintype.card P:ℝ)*ε m := by
    have ev := (C.norm_box tag ht).and (C.balanced_counts tag ht w wn ω ωp marked conn (small m))
    obtain ⟨N,fromN⟩ := eventually_atTop.mp ev
    let n := max N m
    obtain ⟨bounds,⟨a,good⟩⟩ := fromN n (le_max_left ..)
    exact ⟨n,le_max_right ..,a,bounds a,good⟩
  choose n ge a inBox balanced using pick
  have unbounded : Tendsto n atTop atTop := tendsto_atTop_mono ge tendsto_id
  let seq (m : ℕ) (z : P×L) := C.normCount tag (n m) (a m) z.1 z.2
  have allBox (m) : seq m∈Set.Icc (0 : P×L→ℝ) (fun z => (V z.2).degree+1) :=
    ⟨fun z => (inBox m z.1).1 z.2,fun z => (inBox m z.1).2 z.2⟩
  obtain ⟨z,hz,φ,strict,lim⟩ := isCompact_Icc.tendsto_subseq allBox
  let b (p : P) (l : L) := z (p,l)
  let B (m : ℕ) (p : P) := C.normCount tag (n (φ m)) (a (φ m)) p
  have coord (p l) : Tendsto (fun m => B m p l) atTop (𝓝 (b p l)) := tendsto_pi_nhds.mp lim (p,l)
  have cv (p) : Tendsto (fun m => objective (w p) (ω p) (B m p)) atTop (𝓝 (objective (w p) (ω p) (b p))) :=
    ((objective_continuous (wn p) _).tendsto _).comp (tendsto_pi_nhds.mpr (coord p))
  have tail : Tendsto (fun m => (Fintype.card P:ℝ)*ε (φ m)) atTop (𝓝 0) := by
    have h : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have v := (h.comp strict.tendsto_atTop).const_mul (Fintype.card P:ℝ)
    rw [mul_zero] at v
    exact v
  have compare (p q) : objective (w q) (ω q) (b q)≤objective (w p) (ω p) (b p) := by
    have right := (cv p).add tail
    rw [add_zero] at right
    exact le_of_tendsto_of_tendsto' (cv q) right (fun m => balanced (φ m) p q)
  let p₀ := Classical.arbitrary P
  let W := objective (w p₀) (ω p₀) (b p₀)
  have common (p) : objective (w p) (ω p) (b p)=W := (compare p₀ p).antisymm (compare p p₀)
  have row (p) : ω p*W=∏l,(b p l)^(w p l) := by
    have eq := (div_eq_iff (ωp p).ne').mp (common p)
    linarith only [eq,mul_comm (ω p) W]
  have degrees := unbounded.comp strict.tendsto_atTop
  have scale : Tendsto (fun m : ℕ => (M:ℝ)/((m:ℝ)+1)^d*((m+1+d).choose d)) atTop (𝓝 ((M:ℝ)/d.factorial)) := by
    have h := (choose_scale d (1+d)).const_mul (M:ℝ)
    rw [mul_one_div] at h
    exact h.congr fun m => by rw [←Nat.add_assoc]; ring
  have continuousRow (p) := tendsto_finsetProd (univ : Finset L) (fun l _ =>
    ((continuous_rpow_const (wn p l)).tendsto _).comp (coord p l))
  have total : (M:ℝ)/d.factorial ≤ ∑p,∏l,(b p l)^(w p l) := by
    apply le_of_tendsto_of_tendsto' (scale.comp degrees) (tendsto_finsetSum _ (fun p _ => continuousRow p))
    intro m
    have h := C.weighted_spanning tag (a (φ m)) (n (φ m)) G μ prob joint
      (fun p l h => (marked p l).mpr (weights p ▸ h)) M constant
    simpa only [B,weights,Function.comp_apply] using h
  simp_rw [←row] at total
  rw [←sum_mul] at total
  have positive : 0<W := by
    have h : 0<(M:ℝ)/d.factorial := by positivity
    exact pos_of_mul_pos_right (h.trans_le total) (sum_nonneg (fun p _ => (ωp p).le))
  refine ⟨b,W,positive,fun p l => hz.1 (p,l),?_,?_,row,total⟩
  · intro p l zero
    have absent : p∉C.sites l := fun hp => (marked p l).mp hp |>.ne' <| zero
    have eq (m : ℕ) : B m p l=0 := by simp [B,normCount,count,absent]
    exact tendsto_nhds_unique (coord p l) (by simp only [eq,tendsto_const_nhds])
  · intro l
    exact le_of_tendsto_of_tendsto' (tendsto_finsetSum _ (fun p _ => coord p l))
      ((V l).norm_capacity.comp degrees) (fun m => C.norm_sum tag ht _ _ l)

end
end TightJoints.Varieties.Incidences
