import ConvexHoles.BinaryReindex
import ConvexHoles.HoleEstimates
import ConvexHoles.NetInputs
import ConvexHoles.TheoremEleven

namespace ConvexHoles
open AlmostNets Finset Real Filter Asymptotics
open scoped Classical Topology
noncomputable section

/-- Proposition 5. An almost net gives a general-position set of the same
cardinality in the same dimension, with the source's upper bound on holes. -/
theorem proposition_five {D n : ℕ} (hd : 2≤D) {T ε : ℝ} {X : Finset (Point D)}
    (net : IsAlmostNet 2 n T ε X) (cube : ∀ x∈X, HalfOpenCube x)
    (pos : 0<T) (nonneg : 0≤ε) (small : ε<1) :
    ∃ V : Finset (Space D), V.card=X.card ∧ GeneralPosition V ∧ BoundedHoles V (almostHoleBound D T ε) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show D≠0 by omega)
  obtain ⟨Y,card,binary,_⟩ := binary_reindex (by omega) net cube pos nonneg small
  have good := proposition_twelve (by omega : 1≤d) binary
  have holes := theorem_eleven (goodParameter_pos d pos nonneg) good
  obtain ⟨V,size,gp,bound⟩ := general_position_of_good_bound pos nonneg _ holes
  exact ⟨V,size.trans ((hortonPoint_image_card Y).trans card),gp,bound⟩

def exactHoleBound (d t : ℕ) : ℕ := 2^d*(2^(t+d-1)-2^t+1)

theorem exactHoleBound_cast {d : ℕ} (hd : 0<d) (t : ℕ) :
    (exactHoleBound d t : ℝ) = almostHoleBound d ((2:ℝ)^t) 0 := by
  have exp : t≤t+d-1 := by omega
  simp only [exactHoleBound, Nat.cast_mul, Nat.cast_add,
    Nat.cast_sub (Nat.pow_le_pow_right (by decide : 0<2) exp), Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one, almostHoleBound, add_zero, one_mul, sub_zero]
  rw [show t+d-1=t+(d-1) by omega, pow_add]
  ring

/-- Proposition 4 specializes Proposition 5 to a classical exact net. -/
theorem proposition_four {d t m : ℕ} (hd : 2≤d) {X : Finset (Point d)} (net : ExactNet X t m) :
    ∃ V : Finset (Space d), V.card=2^m ∧ GeneralPosition V ∧
      ∀ A : Finset (Space d), IsHole V A → A.card ≤ exactHoleBound d t := by
  obtain ⟨V,size,gp,bound⟩ := proposition_five hd net.toAlmostNet net.cube (by positivity)
    (by norm_num) (by norm_num)
  refine ⟨V,size.trans net.size,gp,?_⟩
  intro A hole
  have le := bound A hole
  rw [← exactHoleBound_cast (by omega : 0<d)] at le
  exact_mod_cast le

theorem bound_from_sequence {s t : ℕ} (hs : 0<s) {X : BinaryExpansion s}
    (seq : ExactSequence X t) : guaranteedSize (s+1) ≤ exactHoleBound (s+1) t := by
  apply csSup_le'
  rintro l ⟨N,forall_sets⟩
  let m := max N (t+1)
  have high : t<m := by dsimp [m]; omega
  have net := sequence_to_net seq high
  obtain ⟨V,card,gp,holes⟩ := proposition_four (by omega) net
  have size : N≤V.card := by rw [card]; exact (le_max_left ..).trans (Nat.lt_two_pow_self.le)
  obtain ⟨A,sz,isHole⟩ := forall_sets V size gp
  exact sz ▸ holes A isHole

/-- The dimension-dependent estimate before passing to big O in Theorem 6. -/
theorem sixth_bound {d : ℕ} (hd : 2≤d) :
    (guaranteedSize d:ℝ) ≤ 4200*((4:ℝ)^d*d*log d) := by
  obtain ⟨T,positive,small,nets⟩ := exists_third_error d hd
  have one : (1:ℝ)≤d := by exact_mod_cast (show 1≤d by omega)
  have Kpos : 0≤4200*((4:ℝ)^d*d*log d) := by have := log_nonneg one; positivity
  apply guaranteedSize_from_net_family positive Kpos
  intro n
  obtain ⟨X,net,cube⟩ := nets n
  have size : X.card=2^n*T := by exact_mod_cast net.size
  obtain ⟨V,card,gp,bound⟩ := proposition_five hd net cube (by exact_mod_cast positive)
    (by norm_num) (by norm_num)
  exact ⟨V,card.trans size,gp,fun A h => (bound A h).trans (third_error_bound hd positive small)⟩

theorem theorem_six :
    (fun d : ℕ => (guaranteedSize d:ℝ)) =O[atTop] (fun d : ℕ => (4:ℝ)^d*d*log d) :=
  asymptotic_holes (fun _ => sixth_bound)

end
end ConvexHoles
