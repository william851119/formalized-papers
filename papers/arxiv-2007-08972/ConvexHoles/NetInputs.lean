import ConvexHoles.ExactSequences
import AlmostNets.Coarse
import AlmostNets.TheoremOne

namespace ConvexHoles
open AlmostNets Real
open scoped Classical
noncomputable section

/-- An exact binary net of quality t is an almost net of multiplicity 2^t
and error zero at level m-t, on the very same finite set. -/
theorem ExactNet.toAlmostNet {d t m : ℕ} {P : Finset (Point d)} (h : ExactNet P t m) :
    IsAlmostNet 2 (m-t) ((2:ℝ)^t) 0 P := by
  refine ⟨fun x hx => HalfOpenCube.closed (h.cube x hx), ?_, ?_⟩
  · rw [h.size, Nat.cast_pow, Nat.cast_ofNat, ←pow_add, Nat.sub_add_cancel h.level]
  · intro B level
    let a (i : Fin d) : Prefix := ⟨B.depth i, B.address i⟩
    have counts := h.boxes a level
    have eq : B.count P = 2^t := by
      rw [←counts, BasicBox.count]
      congr 1
      ext x
      simp [BasicBox.carrier, Prefix.Contains, a, Set.mem_Ico]
    simp [eq]

/-- The multiplicity T in the almost-net input to Theorem 6 can be chosen
before the level. The constructed points belong to the half-open unit cube. -/
theorem exists_third_error (d : ℕ) (hd : 2≤d) :
    ∃ T : ℕ, 0<T ∧ (T:ℝ) ≤ 900*d*log (2*(d:ℝ)) ∧ ∀ n : ℕ, ∃ P : Finset (Point d),
      IsAlmostNet 2 n T (1/3) P ∧ ∀ x∈P, HalfOpenCube x := by
  obtain ⟨T,pos,upper,cost⟩ := rounded_multiplicity (q:=2) (d:=d) (ε:=(1/3:ℝ))
    (by decide) hd (by norm_num) (by norm_num)
  refine ⟨T,pos,?_,?_⟩
  · convert upper using 1
    unfold boxEntropy
    simp only [Nat.cast_ofNat]
    rw [mul_comm (d:ℝ) 2]
    ring
  · intro n
    obtain ⟨P,net,_,_,exactNet,_⟩ := sampled_radix_net (q:=2) (n:=n) hd pos
      (by norm_num : (0:ℝ)<1/3) (by norm_num : (1/3:ℝ)≤1/2) cost
    exact ⟨P,net,exact_halfOpen exactNet (by decide) (by omega)⟩

end
end ConvexHoles
