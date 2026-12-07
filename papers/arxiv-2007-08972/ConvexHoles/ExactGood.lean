import ConvexHoles.BinaryReindex
import ConvexHoles.GoodNet
import ConvexHoles.NetInputs

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- The exact-net specialization of the good-set parameter following Definition 9. -/
theorem exact_good_parameter (d t : ℕ) :
    goodParameter (d+1) ((2:ℝ)^t) 0 = 2^(t+(d+1))-2^(t+1)+2 := by
  have order : 2^(t+1)≤(2:ℕ)^(t+(d+1)) := Nat.pow_le_pow_right (by decide) (by omega)
  let q : ℕ := 2^(t+(d+1))-2^(t+1)+2
  have asReal : (2:ℝ)^(d+1)*((1+0)*2^t)-2*((1-0)*2^t)+2=(q:ℝ) := by
    dsimp [q]
    push_cast [Nat.cast_sub order]
    simp only [pow_add,pow_one]
    ring
  rw [goodParameter,asReal,Nat.floor_natCast]

/-- An exact (t,m,d+1)-net gives a good binary set of the same size. -/
theorem exact_net_good {d t m : ℕ} (hd : 1≤d) {X : Finset (AlmostNets.Point (d+1))}
    (net : ExactNet X t m) :
    ∃ b : ℕ, ∃ Y : Finset (BinaryPoint (d+1) b),
      Y.card = 2^m ∧ IsGood Y (2^(t+(d+1))-2^(t+1)+2) := by
  obtain ⟨Y,size,ok,_⟩ := binary_reindex (by omega) net.toAlmostNet net.cube
    (by positivity) (by norm_num) (by norm_num)
  exact ⟨_,Y,size.trans net.size,exact_good_parameter d t ▸ proposition_twelve hd ok⟩

end
end ConvexHoles
