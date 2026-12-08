import KKEntropy.FlatCountsClock
import Mathlib.Data.Finset.Max

namespace KKEntropy.Questions.FlatCounts.Balance
open Finset Function
open scoped Classical
noncomputable section
variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Lower the handicaps of a set of joints by the same integer. -/
def lower (a : P→ℤ) (S : Finset P) (t : ℕ) (p : P) := a p-if p∈S then (t:ℤ) else 0

omit [Fintype P] in
theorem lower_succ (a : P→ℤ) (S : Finset P) (t : ℕ) : lower a S (t+1)=lower (lower a S t) S 1 := by
  funext p; by_cases yes : p∈S <;> simp [lower,yes]; omega

private theorem gap {W : P→ℕ} {D : ℕ} {p q : P} (large : W p+Fintype.card P*D<W q) :
    ∃ m, W p≤m ∧ m+D<W q ∧ ∀x,W x≤m ∨ m+D<W x := by
  let J := Fintype.card P
  change W p+J*D<W q at large
  let h (i : Fin J) := W p+i.val*D
  have room (i : Fin J) : h i+D<W q := by
    have le := Nat.mul_le_mul_right D (show i.val+1≤J from i.isLt)
    dsimp [h]; rw [Nat.add_mul,one_mul] at le; omega
  by_contra! bad
  have witnesses (i : Fin J) : ∃z,h i<W z ∧ W z≤h i+D := by
    exact bad (h i) (Nat.le_add_right ..) (room i)
  choose z belongs using witnesses
  let f (i : Fin J) : (univ.erase p : Finset P) :=
    ⟨z i,mem_erase.mpr ⟨fun eq => by have low := (belongs i).1; rw [eq] at low; dsimp [h] at low; omega,mem_univ _⟩⟩
  have inj : Injective f := by
    have strict {i j : Fin J} (lt : i<j) : W (z i)<W (z j) := by
      have le := Nat.mul_le_mul_right D (show i.val+1≤j.val from lt)
      rw [Nat.add_mul,one_mul] at le
      have hi := (belongs i).2
      have hj := (belongs j).1
      dsimp [h] at *
      omega
    intro i j eq
    have same := congrArg (fun t : ↥(univ.erase p) => W t.val) eq
    change W (z i)=W (z j) at same
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact False.elim ((strict lt).ne same)
    · rfl
    · exact False.elim ((strict gt).ne same.symm)
  have count := Fintype.card_le_of_injective f inj
  have nonempty : 0<J := Fintype.card_pos_iff.mpr ⟨p⟩
  simp only [Fintype.card_fin,Fintype.card_coe,card_erase_of_mem (mem_univ p),card_univ] at count
  change J≤J-1 at count
  omega

/-- A base larger than the number of joints makes a single decrease above
a level dominate every increase at or below that level. -/
private theorem score_decreases {U V : P→ℕ} (S : Finset P) (h : ℕ) {p : P}
    (high : ∀ q∈S,V q≤U q) (low : ∀ q∉S,V q≤h)
    (over : h<U p) (decline : V p<U p) :
    let B := Fintype.card P+2
    (∑ q,B^(V q)) < ∑ q,B^(U q) := by
  let J := Fintype.card P
  let B := J+2
  have bp : 0<B := by dsimp [B]; omega
  have pointBound (q : P) : B^(V q)≤B^(U q)+B^h := by
    by_cases inS : q∈S
    · exact (Nat.pow_le_pow_right bp (high q inS)).trans (Nat.le_add_right ..)
    · exact (Nat.pow_le_pow_right bp (low q inS)).trans (Nat.le_add_left ..)
  let R := (univ : Finset P).erase p
  have excess := sum_le_sum (s:=R) (fun q _ => pointBound q)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at excess
  have size : R.card≤J := (card_le_card (erase_subset p univ)).trans_eq card_univ
  have err := Nat.mul_le_mul_right (B^h) size
  have ub := Nat.pow_le_pow_right bp (show V p≤U p-1 by omega)
  have lb := Nat.mul_le_mul_left (J+1) (Nat.pow_le_pow_right bp (show h≤U p-1 by omega))
  have pow : B^(U p) = B^(U p-1)*B := by conv_lhs => rw [show U p=U p-1+1 by omega,pow_succ]
  have ph : 0<B^h := Nat.pow_pos bp
  have score (W : P→ℕ) : (∑ q,B^(W q))=(∑ q∈R,B^(W q))+B^(W p) := (sum_erase_add univ _ (mem_univ p)).symm
  change (∑ q,B^(V q)) < ∑ q,B^(U q)
  rw [score,score]
  rw [pow]
  change (∑ q∈R,B^(V q))+B^(V p) < (∑ q∈R,B^(U q))+B^(U p-1)*(J+2)
  nlinarith only [lb,ub,excess,err,ph]

abbrev Counts (P : Type*) := (P→ℤ)→P→Fin 3→ℕ

def mass (b : Counts P) (a : P→ℤ) (p : P) := ∏i,b a p i

/-- Existence of almost-balanced additive integer handicaps on one
connected component. The hypotheses are one-step monotonicity, a uniform
one-step change bound, conservation of all local ranks, and exhaustion
along a cut when its handicaps are moved far enough. -/
theorem exists_handicap (b : Counts P) (D : ℕ)
    (high : ∀ a S p, p∈S → ∀i,b (lower a S 1) p i≤b a p i)
    (low : ∀ a S p, p∉S → ∀i,b a p i≤b (lower a S 1) p i)
    (change : ∀ a S p,p∉S → mass b (lower a S 1) p ≤ mass b a p+D)
    (conserve : ∀a S, (∑p,∑i,b (lower a S 1) p i)=∑p,∑i,b a p i)
    (exhaust : ∀a (S : Finset P), S.Nonempty → S≠univ → ∃ t p,p∈S ∧ mass b (lower a S t) p=0) :
    ∃a : P→ℤ, ∀p q, mass b a q≤mass b a p+Fintype.card P*D := by
  let B := Fintype.card P+2
  let score (a : P→ℤ) := ∑p,B^(mass b a p)
  have someScore : ∃k,∃a,score a=k := ⟨_,0,rfl⟩
  obtain ⟨α,eq⟩ := Nat.find_spec someScore
  have min (a : P→ℤ) : score α≤score a := eq ▸ Nat.find_min' someScore ⟨a,rfl⟩
  refine ⟨α,fun p q => ?_⟩
  by_contra! large
  obtain ⟨m,below,above,gap⟩ := gap large
  let S := univ.filter fun j => m+D<mass b α j
  have hi (j : P) (hj : j∈S) : m+D<mass b α j := (mem_filter.mp hj).2
  have lo (j : P) (hj : j∉S) : mass b α j≤m := (gap j).resolve_right (fun bad => hj (mem_filter.mpr ⟨mem_univ _,bad⟩))
  have stable (a : P→ℤ) (fixed : b a=b α) : b (lower a S 1)=b α := by
    have same (j : P) : mass b a j=mass b α j := by simp only [mass,fixed]
    have highW (j : P) (hj : j∈S) : mass b (lower a S 1) j ≤ mass b a j :=
      prod_le_prod' fun i _ => high a S j hj i
    have lowW (j : P) (hj : j∉S) : mass b (lower a S 1) j≤m+D :=
      (change a S j hj).trans (Nat.add_le_add_right ((same j).le.trans (lo j hj)) _)
    have preserve (j : P) (hj : j∈S) : mass b (lower a S 1) j=mass b a j := by
      refine le_antisymm (highW j hj) (le_of_not_gt fun drop => ?_)
      have fall := score_decreases (p:=j) S (m+D) highW lowW ((hi j hj).trans_eq (same j).symm) drop
      have ident : score a=score α := by simp only [score,same]
      exact (not_lt_of_ge (min _)) (fall.trans_eq ident)
    have monotone (j : P) (i : Fin 3) : b a j i≤b (lower a S 1) j i := by
      by_cases hj : j∈S
      · by_contra! strict
        have nonzero : 0<mass b (lower a S 1) j := (show 0<mass b α j from by have := hi j hj; omega).trans_eq ((preserve j hj).trans (same j)).symm
        have positive (i : Fin 3) : 0<b (lower a S 1) j i := by
          by_contra! bad
          have zero := prod_eq_zero (s:=univ) (mem_univ i) (Nat.eq_zero_of_le_zero bad)
          exact nonzero.ne' zero
        exact (preserve j hj).not_lt <| prod_lt_prod (fun k _ => positive k)
          (fun k _ => high a S j hj k) ⟨i,mem_univ _,strict⟩
      · exact low a S j hj i
    have each (j : P) (i : Fin 3) : b (lower a S 1) j i=b a j i := by
      refine le_antisymm (le_of_not_gt fun h => ?_) (monotone j i)
      have row := sum_lt_sum (s:=univ) (fun k _ => monotone j k) ⟨i,mem_univ _,h⟩
      have strict := sum_lt_sum (s:=univ) (fun y _ => sum_le_sum (s:=univ) (fun k _ => monotone y k)) ⟨j,mem_univ _,row⟩
      exact (conserve a S).symm.not_lt strict
    exact (funext fun j => funext (each j)).trans fixed
  have forever (t : ℕ) : b (lower α S t)=b α := by
    induction t with
    | zero => rw [show lower α S 0=α by funext p; simp [lower]]
    | succ t ih => rw [lower_succ]; exact stable _ ih
  have inside : q∈S := mem_filter.mpr ⟨mem_univ _,above⟩
  have outside : p∉S := fun hp => by have := hi p hp; omega
  have proper : S≠univ := fun h => outside (h ▸ mem_univ p)
  obtain ⟨t,j,hj,zero⟩ := exhaust α S ⟨q,inside⟩ proper
  have positive := hi j hj
  unfold mass at zero positive
  rw [forever] at zero
  omega

end
end KKEntropy.Questions.FlatCounts.Balance
