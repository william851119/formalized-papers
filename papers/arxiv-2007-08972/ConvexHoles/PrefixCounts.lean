import ConvexHoles.BinaryNet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

private theorem shorten_lengths {d : ℕ} (a : Fin d → ℕ) (n : ℕ) (room : n ≤ ∑ i, a i) :
    ∃ b : Fin d → ℕ, (∀ i, b i ≤ a i) ∧ ∑ i, b i = n := by
  induction d generalizing n with
  | zero =>
    simp only [Finset.univ_eq_empty, sum_empty] at room
    exact ⟨a, fun _ => le_rfl, by simp; omega⟩
  | succ d ih =>
    rw [Fin.sum_univ_succ] at room
    let h := min (a 0) n
    have hle : h ≤ n := min_le_right ..
    have fit : n-h ≤ ∑ i : Fin d, a i.succ := by dsimp [h]; omega
    obtain ⟨b,le,s⟩ := ih (fun i => a i.succ) _ fit
    refine ⟨Fin.cons h b, Fin.forall_fin_succ.mpr ⟨min_le_left .., fun i => le i⟩, ?_⟩
    simp [Fin.sum_univ_succ, s, Nat.add_sub_of_le hle]

/-- Coarse prefix counts also give the upper bound for deeper constraints, since
dropping final digits enlarges their cell. -/
theorem cell_upper_all {d m n : ℕ} {Y : Finset (BinaryPoint d m)} {T ε : ℝ}
    (net : BinaryAlmostNet Y n T ε) (a : Fin d → Prefix) :
    ((prefixCell Y a).card:ℝ) ≤ (2:ℝ)^(n-∑ i, (a i).len)*((1+ε)*T) := by
  by_cases shallow : (∑ i, (a i).len) ≤ n
  · exact (net.boxes a shallow).2
  obtain ⟨b,le,total⟩ := shorten_lengths (fun i => (a i).len) n (le_of_not_ge shallow)
  let p i := Prefix.ofWord (b i) (le i) (a i).addr
  have same : (∑ i, (p i).len)=n := total
  have incl : prefixCell Y a ⊆ prefixCell Y p := by
    intro y hy
    rcases mem_filter.mp hy with ⟨hy,hp⟩
    exact mem_filter.mpr ⟨hy,fun i => Prefix.shorten (hp i) _ (le i)⟩
  have bound := (net.boxes p same.le).2
  rw [same, Nat.sub_self, pow_zero, one_mul] at bound
  rw [Nat.sub_eq_zero_of_le (by omega),pow_zero,one_mul]
  have smaller : ((prefixCell Y a).card:ℝ) ≤ (prefixCell Y p).card := by exact_mod_cast card_le_card incl
  exact smaller.trans bound

theorem net_level_le_word {d m n : ℕ} {Y : Finset (BinaryPoint (d+1) m)} {T ε : ℝ}
    (net : BinaryAlmostNet Y n T ε) : n ≤ m := by
  let a : Fin (d+1) → Prefix := Fin.cons ⟨n,0⟩ (fun _ => Prefix.empty)
  have total : (∑ i, (a i).len)=n := by simp [a, Fin.sum_univ_succ, Prefix.empty]
  have count := (net.boxes a total.le).1
  have pos : 0 < ((prefixCell Y a).card:ℝ) :=
    (mul_pos (by positivity) (mul_pos (sub_pos.mpr net.small) net.positive)).trans_le count
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (prefixCell Y a).card by exact_mod_cast pos)
  exact ((mem_filter.mp hy).2 0).1

end
end ConvexHoles
