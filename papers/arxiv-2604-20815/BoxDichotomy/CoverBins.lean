import BoxDichotomy.CoverRanges
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

namespace BoxDichotomy.Cover
open Finset
open scoped Classical
noncomputable section

abbrev Nodes (H : ℕ) := (h : Fin (H+1)) × Fin (2^(H-h.val))

/-- Choose a tree just large enough to contain all rank bins. -/
def height (n p : ℕ) := Nat.log 2 (n/p+1)+1

theorem bin_lt (n p : ℕ) : n/p<2^(height n p) := by
  simpa only [height] using (Nat.lt_pow_succ_log_self (by decide : 1<2) (n/p+1)).le.trans_lt'
    (Nat.lt_succ_self _)

theorem leaves_le (n p : ℕ) : 2^(height n p)≤2*(n/p+1) := by
  rw [height,pow_succ,Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (Nat.succ_ne_zero (n/p)))

theorem node {H h i : ℕ} (hh : h≤H) (tile : i<2^H) : i/2^h<2^(H-h) := by
  apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
  rwa [←pow_add,Nat.sub_add_cancel hh]

theorem node_count (H : ℕ) : Fintype.card (Nodes H)≤2^(H+1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  induction H with
  | zero => decide
  | succ H ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Nat.sub_zero,Fin.val_succ,Nat.add_sub_add_right]
    rw [pow_succ 2 (H+1)]
    omega

/-- Bound total incidence in a family by a bound on the number of occurrences of each label. -/
theorem sum_sizes {X N : Type*} [Fintype X] [Fintype N] (S : N→Finset X) (r : ℕ)
    (freq : ∀x,(univ.filter (fun i=>x∈S i)).card≤r) :
    ∑i,(S i).card ≤ r*Fintype.card X := by
  calc ∑i,(S i).card = ∑x,(univ.filter (fun i=>x∈S i)).card := by
          have count (i : N) : (S i).card=∑x:X,if x∈S i then 1 else 0 := by
            rw [←sum_filter]; simp
          simp only [count,card_eq_sum_ones,sum_filter]
          exact sum_comm
       _ ≤ ∑_x:X,r := sum_le_sum fun x _=>freq x
       _ = _ := by simp [Nat.mul_comm]

/-- Each rank bin contains at most p labels even when coordinates are tied. -/
theorem bin_width {X : Type*} [Fintype X] (e : X ≃ Fin (Fintype.card X)) {p : ℕ}
    (hp : 0<p) (j : ℕ) :
    (univ.filter (fun x=>(e x).val/p=j)).card≤p := by
  let f (x : X) := (e x).val%p
  apply le_trans (card_le_card_of_injOn f (t:=range p) ?_ ?_) (card_range p).le
  · exact fun x _=>mem_range.mpr (Nat.mod_lt _ hp)
  · intro x hx y hy eq
    apply e.injective
    apply Fin.ext
    have xq := (mem_filter.mp hx).2
    have yq := (mem_filter.mp hy).2
    have xe := Nat.mod_add_div (e x).val p
    have ye := Nat.mod_add_div (e y).val p
    change (e x).val%p=(e y).val%p at eq
    rw [xq,←yq,eq,ye] at xe
    exact xe.symm

end
end BoxDichotomy.Cover
