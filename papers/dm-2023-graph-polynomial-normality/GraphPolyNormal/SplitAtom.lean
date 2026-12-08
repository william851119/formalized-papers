import GraphPolyNormal.SplitGraphs
import GraphPolyNormal.CoefficientAtom

namespace GraphPolyNormal.Examples
open Finset SimpleGraph Polynomial Match Filter Real
open scoped Classical Topology
noncomputable section

private theorem eval_positive (G : SimpleGraph V) [Fintype V] [DecidableEq V] : 0<(matchingPolynomial G).eval 1 := by
  change 0<(indepOn G.lineGraph univ).eval 1
  have m : (∅:Finset G.edgeSet)∈independentSets G.lineGraph univ := by simp [IsIndepSet]
  simpa [indepOn,eval_finsetSum] using (show (0:ℝ)<(independentSets G.lineGraph univ).card from
    Nat.cast_pos.mpr (card_pos.mpr ⟨_,m⟩))

theorem split_atom (a b l : ℕ) (c : Bool) {δ : ℝ} (pos : 0<δ) (ap : 0<a)
    (margin : (1+δ)*(a:ℝ)≤b) :
    exp (-(1/δ+1/δ^2))≤mass (matchingPolynomial (splitGraph a b l c)) a := by
  let g := δ*(a:ℝ)
  let K := 1/δ+1/δ^2
  have ar : 0<(a:ℝ) := Nat.cast_pos.mpr ap
  have gp : 0<g := mul_pos pos ar
  have room : a≤b := by exact_mod_cast (show (a:ℝ)≤b by nlinarith [mul_pos pos ar])
  have m : (a:ℝ)+g≤b+1 := by dsimp [g]; linarith [show (1+δ)*(a:ℝ)=a+δ*a by ring]
  have bound := split_partition_bound a b l c gp room m
  have eq : 1+1/g+(a:ℝ)/g^2=1+K/a := by dsimp [g,K]; field_simp; ring
  have kp : 0≤K := add_nonneg (one_div_nonneg.mpr pos.le) (one_div_nonneg.mpr (sq_nonneg _))
  have power : (1+K/a)^a≤exp K := calc
    _ ≤ (exp (K/a))^a := pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (K/a)]) _
    _ = exp K := by rw [←exp_nat_mul]; congr 1; field_simp
  rw [eq] at bound
  have norm := bound.trans (mul_le_mul_of_nonneg_left power (Nat.cast_nonneg _))
  rw [mass,le_div_iff₀ (eval_positive _),split_top_count _ _ _ _ room,exp_neg]
  change (exp K)⁻¹*_≤_
  rw [inv_mul_le_iff₀ (exp_pos _),mul_comm (exp K)]
  exact norm

theorem no_split_normal (b l : ℕ→ℕ) (c : Bool) {δ : ℝ} (pos : 0<δ)
    (margin : ∀ᶠ n : ℕ in atTop,(1+δ)*(n:ℝ)≤b n) :
    ¬Normal (fun n=>matchingPolynomial (splitGraph n (b n) (l n) c)) := by
  intro normal
  have van := atom_vanishes normal (fun n k=>by
    unfold mass
    refine div_nonneg ?_ (eval_positive _).le
    rw [matchingPolynomial,independence_coeff]; positivity) (fun n=>n)
  let c₀ := exp (-(1/δ+1/δ^2))
  have pos₀ : 0<c₀ := exp_pos _
  have bound := van.eventually_lt_const pos₀
  obtain ⟨n,upper,lower,live⟩ := (bound.and (margin.and (eventually_ge_atTop 1))).exists
  exact (not_lt_of_ge (split_atom n _ _ _ pos live lower)) upper

end
end GraphPolyNormal.Examples
