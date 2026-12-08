import KKEntropy.ShadowScalar
import CliquePowers.OrderedProfile
import Mathlib.Combinatorics.SetFamily.Shadow

namespace KKEntropy
open CliquePowers CliquePowers.Entropy Finset Real
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} {A : Finset (Finset V)}

/-- Equation (4.1). The Bernoulli mixture compares the diagonal with the
next distinct element of a uniformly ordered set from the family. -/
theorem equation4_1 (ne : Nonempty (Ordered A d)) (k : ℕ) (hk : k+2≤d) :
    let H := prefixH (Ordered.law ne) Ordered.tuple
    exp (H (k+2)-H (k+1)) + 1 ≤ exp (H (k+1)-H k) := by
  have h := Ordered.lemma8 ne ⟨k,by omega⟩ ⟨k+1,by omega⟩ rfl
  simpa only [Ordered.size,stepH_eq] using h

/-- Theorem 1.2 by the direct entropy argument of §4.1. The shadow consists
of all results of deleting a single point from a member of the family. -/
theorem theorem1_2 (hd : 0<d) (un : Uniform A d) {t : ℝ} (ht : (d:ℝ)≤t)
    (count : (A.card:ℝ)=realChoose t d) : realChoose t (d-1)≤A.shadow.card := by
  have factors : 0<falling t d := by
    apply prod_pos
    intro i hi
    have small : (i:ℝ)<d := by exact_mod_cast mem_range.mp hi
    linarith
  have pos : 0<A.card := by
    have pos : (0:ℝ)<A.card := by rw [count]; exact div_pos factors (by positivity)
    exact_mod_cast pos
  let ne := Ordered.inhabited (card_pos.mp pos) un
  let H := prefixH (Ordered.law ne) Ordered.tuple
  let r := d-1
  let M := d.factorial*A.card
  let N := r.factorial*A.shadow.card
  have rank : r≤d := Nat.sub_le ..
  have initial := Ordered.prefix_block_card_le ne r rank A.shadow (by
    intro S hS R hR
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hR
    exact mem_shadow_iff_exists_mem_card_add_one.mpr ⟨S,hS,sub,by rw [un S hS,sz]; dsimp [r]; omega⟩)
  rw [Ordered.prefix_block ne r rank] at initial
  have prefixN : exp (H r)≤(N:ℝ) := by simpa only [N,Nat.cast_mul] using initial
  have npos : 0<N := by exact_mod_cast (exp_pos _).trans_le prefixN
  have hm : H d=log M := by simpa only [H,M,Nat.cast_mul] using Ordered.prefix_full ne un
  have hn : H r ≤ log N := (le_log_iff_exp_le (Nat.cast_pos.mpr npos)).mpr prefixN
  have all : (M:ℝ)=∏ i ∈ range d, (t-(i:ℝ)) := by
    dsimp only [M]
    rw [Nat.cast_mul,count,realChoose,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    rfl
  have bound := shadow_profile_bound id H hd (Nat.mul_pos (Nat.factorial_pos d) pos) npos
    (fun hij _ => hij) (prefixH_zero ..) hm hn (fun k hk => by simpa using equation4_1 ne k hk)
    (le_trans (by exact_mod_cast rank : (r:ℝ)≤d) ht) all
  change falling t r ≤ (N:ℝ) at bound
  rw [realChoose,div_le_iff₀ (by positivity)]
  simpa only [N,Nat.cast_mul,mul_comm] using bound

end
end KKEntropy
