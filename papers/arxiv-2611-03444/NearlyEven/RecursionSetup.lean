import NearlyEven.RecursionSizes
import NearlyEven.BlockPartition
import NearlyEven.ChildSpec
import NearlyEven.PrivateBlocks
import NearlyEven.Suffixes
import NearlyEven.ScalarGap

namespace NearlyEven
open Finset Filter Real
open scoped Classical
noncomputable section

namespace BlockPartition
variable {V : Type} [Fintype V] [LinearOrder V] {p : ℝ} {n s b m : ℕ}
variable {J : Instance V p n} (D : BlockPartition J.B s b m)

def spec (ground : s≤m^2)
    (size : ((s:ℝ)+1)^(2*⌈sqrt (s:ℝ)⌉₊+1)≤exp ((m:ℝ)^(3/4:ℝ))) (i : Fin b) :
    ChildSpec J D.A (D.block i) (D.other i) (Scan.family D.A ⌈sqrt (D.A.card:ℝ)⌉₊) := by
  obtain ⟨ad,dc,cov⟩ := D.other_spec i
  refine ⟨D.A_disjoint i,ad,dc,cov,by simpa only [D.A_card,D.block_card] using ground,
    fun _ h=> (Scan.mem_family.mp h).1,?_⟩
  have count := (Nat.cast_le (α:=ℝ)).mpr (Scan.lemma2_4 D.A ⌈sqrt (D.A.card:ℝ)⌉₊)
  rw [D.A_card,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at count
  simpa only [D.A_card,D.block_card] using count.trans size

end BlockPartition

theorem recursion_of_instance {p : ℝ} (_hp : 0<p) (hq : p<1)
    (per_instance : ∀ᶠ s : ℕ in atTop,∀{m b : ℕ},0<s→0<m→0<b→(s:ℝ)≤(m:ℝ)^(4/3:ℝ) →
      ∀{V : Type} [Fintype V] [DecidableEq V] (J : Instance V p (s+b*m)),
      J.failureProbability ≤ (failureRate p m)^b + Scalar.error (min p (1-p)) (s+b*m) s ∧
      (1-failureRate p m)*(1-Scalar.error (min p (1-p)) (s+b*m) s)≤1-J.failureProbability) :
    Scalar.Recurrence (failureRate p) (min p (1-p)) := by
  obtain ⟨s₀,tail⟩ := eventually_atTop.mp per_instance
  refine ⟨s₀,?_⟩
  intro s m b sp mp bp hs fit
  let ε := Scalar.error (min p (1-p)) (s+b*m) s
  have e0 : 0≤ε := mul_nonneg (exp_pos _).le (rpow_nonneg
    (sub_nonneg.mpr ((min_le_left p (1-p)).trans hq.le)) _)
  have cap := @tail s hs m b sp mp bp fit
  constructor
  · apply failureRate_le (add_nonneg (pow_nonneg (failureRate_nonneg ..) _) e0)
    intro V fv dv J
    exact (cap J).1
  · have f0 := failureRate_nonneg p m
    have f1 := failureRate_le_one p m
    have zero : 0≤1-(1-failureRate p m)*(1-ε) := by nlinarith [mul_nonneg (sub_nonneg.mpr f1) e0]
    have upper := failureRate_le (p:=p) (n:=s+b*m) zero
      (fun _ _ _ J=>by have := (cap J).2; change (1-failureRate p m)*(1-ε)≤1-J.failureProbability at this; linarith)
    linarith

end
end NearlyEven
