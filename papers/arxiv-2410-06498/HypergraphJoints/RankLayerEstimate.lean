import HypergraphJoints.RankLipschitz
import Mathlib.Data.Nat.Choose.Bounds

namespace HypergraphJoints.Pattern.Configuration
open Finset
open scoped Classical

private theorem choose_shift (N t b : ℕ) :
    (N+t).choose (b+1) ≤ N.choose (b+1)+t*(N+t)^b := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [←Nat.add_assoc,Nat.choose_succ_succ']
    have mono : (N+t)^b ≤ (N+t+1)^b := Nat.pow_le_pow_left (by omega) _
    calc
      _ ≤ (N+t)^b + (N.choose (b+1)+t*(N+t)^b) :=
        Nat.add_le_add (Nat.choose_le_pow _ _) ih
      _ ≤ (N+t+1)^b + (N.choose (b+1)+t*(N+t+1)^b) :=
        Nat.add_le_add mono (Nat.add_le_add_left (Nat.mul_le_mul_left _ mono) _)
      _ = _ := by ring

/-- A finite remainder for the binomial layer in Lemma 4.4. In flat
dimension one the error term vanishes identically. -/
theorem rank_layer_estimate (n k : ℕ) (pos : 0<k) :
    (n+1+k).choose k-(n+k).choose k ≤
    (n+1).choose (k-1)+(k-1)*k^(k-2)*(n+1)^(k-2) := by
  obtain _|k := k
  · omega
  rw [show n+1+(k+1)=(n+(k+1))+1 by omega,Nat.choose_succ_succ']
  simp only [Nat.add_sub_cancel]
  cases k with
  | zero => simp
  | succ b =>
    change (n+(b+1+1)).choose (b+1) ≤
      (n+1).choose (b+1)+(b+1)*(b+1+1)^b*(n+1)^b
    rw [show n+(b+1+1)=n+1+(b+1) by omega]
    apply (choose_shift (n+1) (b+1) b).trans
    apply Nat.add_le_add_left
    rw [Nat.mul_assoc,←Nat.mul_pow]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    nlinarith

variable {d r : ℕ} {K P : Type*} [Field K] [Fintype P] {H : Pattern d r}
    {L : Fin r→Type*} (C : Configuration K H P L)

/-- The source's leading binomial and an explicit lower-order term.
The coefficient depends only on the flat dimension, which is less than d. -/
theorem lemma4_4_binomial (tag : P→ℕ) (a b : P→ℤ) (n : ℕ) (i : Fin r) (l : L i)
    (p : C.sites i l) :
    |(C.rankCount tag b (n+1) p.val i l:ℤ)-(C.rankCount tag a (n+1) p.val i l:ℤ)|≤
      (∑q : C.sites i l,|(b q.val-b p.val)-(a q.val-a p.val)|)*
      (((n+1).choose (H.dim i-1)+(H.dim i-1)*(H.dim i)^(H.dim i-2)*(n+1)^(H.dim i-2):ℕ):ℤ) := by
  refine (C.lemma4_4 tag a b n i l p).trans (mul_le_mul_of_nonneg_left ?_
    (sum_nonneg fun _ _=>abs_nonneg _))
  exact_mod_cast rank_layer_estimate n (H.dim i) (H.dim_pos i)

end HypergraphJoints.Pattern.Configuration
