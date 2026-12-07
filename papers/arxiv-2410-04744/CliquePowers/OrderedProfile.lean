import CliquePowers.OrderedGraph
import CliquePowers.OrderedFibers
import CliquePowers.EntropyDecrement
import CliquePowers.EntropyConditionalLaw
import CliquePowers.ScalarBlocks

namespace CliquePowers.Ordered
open Finset Real Entropy
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ} {A : Finset (Finset V)}

/-- The sequence x₁,...,xₜ indexed from zero, with 1 as the value outside the tuple. -/
def profile (ne : Nonempty (Ordered A t)) (i : ℕ) : ℝ := if h : i<t then size ne ⟨i,h⟩ else 1

@[simp] theorem profile_val (ne : Nonempty (Ordered A t)) (i : Fin t) : profile ne i.val=size ne i := by
  simp [profile,i.isLt]

theorem size_one_le (ne : Nonempty (Ordered A t)) (i : Fin t) : 1≤size ne i :=
  Real.one_le_exp (given_nonneg _ _ _)

theorem profile_one_le (ne : Nonempty (Ordered A t)) (i : ℕ) : 1≤profile ne i := by
  unfold profile
  split
  · exact size_one_le _ _
  · rfl

/-- Lemma 8, specialized to choosing and ordering an actual set-family member. -/
theorem lemma8 (ne : Nonempty (Ordered A t)) (i j : Fin t) (adj : j.val=i.val+1) :
    size ne j+1 ≤ size ne i :=
  step_decrement (law ne) tuple i j adj (exchangeable_pair ne i j adj) (fun w _ =>
    (tuple_injective w).ne (by intro h; rw [h] at adj; omega))

theorem profile_step (ne : Nonempty (Ordered A t)) (i : ℕ) (hi : i+1<t) :
    profile ne (i+1)+1≤profile ne i := by
  simpa only [profile,dif_pos hi,dif_pos (show i<t by omega)] using
    lemma8 ne ⟨i,by omega⟩ ⟨i+1,hi⟩ rfl

theorem prefix_block (ne : Nonempty (Ordered A t)) (a : ℕ) (ha : a≤t) :
    profileBlock (profile ne) 0 a=exp (prefixH (law ne) tuple a) := by
  unfold profileBlock
  simp only [Nat.zero_add]
  rw [←Fin.prod_univ_eq_prod_range]
  calc
    _ = ∏ i : Fin a,size ne (Fin.castLE ha i) := by
      apply prod_congr rfl
      intro i _
      exact profile_val ne (Fin.castLE ha i)
    _ = _ := size_product_prefix ne a ha

theorem profile_product (ne : Nonempty (Ordered A t)) (h : Uniform A t) :
    profileBlock (profile ne) 0 t=(t.factorial:ℝ)*A.card := by
  rw [prefix_block ne t le_rfl,prefix_full ne h,exp_log]
  rw [←Nat.cast_mul,←card h]
  exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ne)

theorem segment_block (ne : Nonempty (Ordered A t)) (j m : ℕ) (hm : j+m≤t) :
    profileBlock (profile ne) j m=exp (prefixH (law ne) tuple (j+m)-prefixH (law ne) tuple j) := by
  have prod := profileBlock_append (profile ne) 0 j m
  rw [Nat.zero_add,prefix_block ne (j+m) hm,prefix_block ne j (by omega)] at prod
  rw [exp_sub]
  exact (eq_div_iff (exp_pos _).ne').mpr (by linarith only [prod, mul_comm (exp (prefixH (law ne) tuple j)) (profileBlock (profile ne) j m)])

theorem prefix_block_card_le (ne : Nonempty (Ordered A t)) (r : ℕ) (hr : r≤t) (E : Finset (Finset V))
    (closed : ∀ S∈A,S.powersetCard r⊆E) :
    profileBlock (profile ne) 0 r ≤ (r.factorial:ℝ)*E.card := by
  rw [prefix_block ne r hr,←size_product_prefix ne r hr]
  exact prefix_card_le ne r hr E closed

theorem profile_first_le (ne : Nonempty (Ordered A t)) (ht : 1≤t) : profile ne 0 ≤ Fintype.card V := by
  simpa only [profile,dif_pos (show 0<t by omega)] using firstSize_le_card ne ht

theorem graph_profile_power (G : SimpleGraph V) [DecidableRel G.Adj]
    (ne : Nonempty (Ordered (G.cliqueFinset t) t)) (ht : 2≤t) (p : ℝ) (hp : 0<p) :
    profile ne 0 * (profile ne 1)^p ≤ degreePower G p := by
  simpa only [profile,dif_pos (show 0<t by omega),dif_pos (show 1<t by omega)] using
    graph_entropy_power G ne ht p hp

end
end CliquePowers.Ordered
