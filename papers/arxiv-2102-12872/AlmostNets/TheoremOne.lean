import AlmostNets.CoprimeChoice
import AlmostNets.PolynomialTargets
import AlmostNets.HighSampling
import AlmostNets.SmallSampling
import AlmostNets.UpperParameters

namespace AlmostNets
open Real

/-- The construction and the simultaneous coarser exact net, at any positive level. -/
theorem sampled_radix_net {q d n m : ℕ} [Fact q.Prime] (hd : 2≤d) (mp : 0<m)
    {ε : ℝ} (ep : 0<ε) (small : ε≤1/2)
    (large : 33*(d:ℝ)*radixDegree q d*log q ≤ m*ε^2) :
    ∃ P : Finset (Point d), IsAlmostNet q n m ε P ∧
      ∃ k M : ℕ, IsAlmostNet q k M 0 P ∧ M ≤ d^(4*d)*q^(6*d)*m := by
  let t := radixDegree q d
  have hq := (Fact.out (p:=q.Prime)).two_le
  have ht : 3≤t := (radix_degree_bounds q d hq hd).1
  have hK : 4≤d*t := by nlinarith [Nat.mul_le_mul hd ht]
  have scale : 33*((d*t:ℕ):ℝ)*log q ≤ m*ε^2 := by simpa only [Nat.cast_mul,← mul_assoc] using large
  have total := Nat.mul_le_mul_right m (exact_net_multiplier hq hd)
  by_cases high : 2*(d*t)≤n
  · obtain ⟨p,hp⟩ := choose_coprime_radices q d hd
    obtain ⟨C,num,target,fine,coarse⟩ := polynomial_sampling_inputs p hp (by omega) (by omega) high
    obtain ⟨P,net,exactNet⟩ := high_level_sampling (by omega : 0<d) hK high ep small mp scale C num target
      (radicalPoint p) (radicalPoint_mem p) fine coarse
    exact ⟨P,net,n-2*(d*t),q^(2*(d*t))*m,exactNet,by simpa only [mul_assoc,t] using total⟩
  · obtain ⟨P,net,exactNet⟩ := small_level_sampling hq (by omega : 0<d) (by omega : 0<t) hK
      (sampling_dimension hq hd) (by omega : n<2*(d*t)) ep small mp scale
    refine ⟨P,net,0,q^n*m,exactNet,?_⟩
    apply le_trans _ total
    exact Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by omega : 0<q) (by simpa [mul_assoc,t] using le_of_not_ge high))

/-- Theorem 1, including the exact-net conclusion for the same point set. -/
theorem theorem_one (q d m n : ℕ) [Fact q.Prime] (hd : 2≤d) (hm : 0<m) (_hn : 0<n)
    (size : 400*boxEntropy q d ≤ (m:ℝ)) :
    ∃ P : Finset (Point d), IsAlmostNet q n m (theoremOneError q d m) P ∧
      ∃ k M : ℕ, IsAlmostNet q k M 0 P ∧ M≤d^(4*d)*q^(6*d)*m := by
  obtain ⟨pos,small,budget⟩ := theoremOneError_spec (Fact.out (p:=q.Prime)).two_le hd size
  exact sampled_radix_net hd hm pos small budget

/-- The same multiplicity works for arbitrarily large nets. The choice precedes n. -/
theorem theorem_one_arbitrarily_large (q d : ℕ) [Fact q.Prime] (hd : 2≤d)
    {ε : ℝ} (ep : 0<ε) (small : ε<1/2) :
    ∃ m : ℕ, 0<m ∧ (m:ℝ) ≤ 100*boxEntropy q d/ε^2 ∧
      ∀ n : ℕ, 0<n → ∃ P : Finset (Point d), IsAlmostNet q n m ε P := by
  obtain ⟨m,mp,upper,cost⟩ := rounded_multiplicity (Fact.out (p:=q.Prime)).two_le hd ep small.le
  refine ⟨m,mp,upper,fun n _ ↦ ?_⟩
  obtain ⟨P,net,_⟩ := sampled_radix_net (n:=n) hd mp ep small.le cost
  exact ⟨P,net⟩

end AlmostNets
