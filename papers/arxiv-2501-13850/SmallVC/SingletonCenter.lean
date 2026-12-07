import SmallVC.IntersectingCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace SmallVC
open Finset

private theorem factorial_room (k : ℕ) (big : 3≤k) : (k+2)^2 < 6*k.factorial := by
  induction k, big using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have inc := Nat.mul_lt_mul_of_pos_right ih (Nat.succ_pos k)
    rw [Nat.factorial_succ]
    nlinarith [Nat.mul_le_mul_left ((k+2)^2) (show 2≤k by omega),sq_nonneg k]

private theorem pair_room {n d : ℕ} (hd : 5≤d) (hn : 2*d≤n) :
    d^2*(n-2).choose (d-2) < 6*n^(d-2) := by
  let k := d-2
  let c := (n-2).choose k
  have cp : 0<c := Nat.choose_pos (by dsimp [k]; omega)
  have coeff : d^2 < 6*k.factorial := by
    simpa only [show k+2=d by dsimp [k]; omega] using factorial_room k (by dsimp [k]; omega)
  have cap : k.factorial*c ≤ n^k := by
    rw [show k.factorial*c = (n-2).descFactorial k from (Nat.descFactorial_eq_factorial_mul_choose ..).symm]
    exact ((n-2).descFactorial_le_pow k).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _)
  exact (Nat.mul_lt_mul_of_pos_right coeff cp).trans_le <| by
    change 6*k.factorial*c ≤ 6*n^k
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ cap

theorem petal_room {n d : ℕ} (hd : 2≤d) (hn : 2*d≤n) :
    d*(d-1)*(n-2).choose (d-2) < 6*n^(d-2) := by
  by_cases big : 5≤d
  · exact (Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.mul_le_mul_left d (Nat.sub_le ..))).trans_lt (pair_room big hn)
  have cases_ : d=2 ∨ d=3 ∨ d=4 := by omega
  rcases cases_ with rfl|rfl|rfl
  · simp
  · simp; omega
  · have cap := ((n-2).descFactorial_le_pow 2)
    rw [Nat.descFactorial_eq_factorial_mul_choose] at cap
    norm_num at cap ⊢
    have lt := Nat.pow_lt_pow_left (show n-2<n by omega) (by decide : 2≠0)
    nlinarith

/-- The common-element consequence of Hilton–Milner used in Lemma 5.3.
Branching on transversals handles n=2d as well. -/
theorem common_of_large_intersecting {n d : ℕ} {H : Finset (Finset (Fin n))}
    (hd : 2≤d) (hn : 2*d≤n) (uniform : Uniform H d) (meet : (H : Set (Finset (Fin n))).Intersecting)
    (large : 6*n^(d-2) ≤ H.card) : ∃ v, ∀ A∈H, v∈A := by
  classical
  by_contra no
  have pos : 0<n := by omega
  have hne : H.Nonempty := card_pos.mp (by have := pow_pos pos (d-2); omega)
  have pairBound : H.card ≤ d^2*(n-2).choose (d-2) := by
    simpa using extension_cover_bound uniform meet hd (fun _ s => no_singleton_cover hne no s) 2 ∅ (by simp)
  by_cases big : 5≤d
  · exact (pair_room big hn).not_ge (large.trans pairBound)
  by_cases two : d=2
  · subst d
    norm_num at pairBound large
    omega
  have dim : d=3 ∨ d=4 := by omega
  by_cases cover : ∃ U : Finset (Fin n), U.card=2 ∧ MeetsAll H U
  · obtain ⟨U,size,hits⟩ := cover
    have count := two_cover_bound hd uniform meet hne no size hits
    have room := petal_room hd hn
    have cmp : 2*d ≤ d*(d-1) := by rcases dim with rfl|rfl <;> decide
    exact room.not_ge (large.trans (count.trans (Nat.mul_le_mul_right _ cmp)))
  · have nocover (U : Finset (Fin n)) (small : U.card<3) : ¬MeetsAll H U := by
      by_cases two : U.card=2
      · exact fun hits => cover ⟨U,two,hits⟩
      · exact no_singleton_cover hne no (by omega)
    have triple : H.card ≤ d^3*(n-3).choose (d-3) := by
      simpa using extension_cover_bound uniform meet (by omega : 3≤d) nocover 3 ∅ (by simp)
    rcases dim with rfl|rfl
    · norm_num at triple large
      omega
    · norm_num at triple large
      have h : n-3+3=n := by omega
      by_cases enough : 11≤n
      · nlinarith [Nat.mul_le_mul_right n enough]
      · have cases_ : n=8 ∨ n=9 ∨ n=10 := by omega
        rcases cases_ with rfl|rfl|rfl <;> norm_num at triple large <;> omega

end SmallVC
