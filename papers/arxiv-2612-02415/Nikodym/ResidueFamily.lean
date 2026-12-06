import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Filter.AtTopBot.Basic

/-! The finite array of radicands in Proposition 3.2 of the Nikodym paper. -/

open Filter Finset
namespace Nikodym

private noncomputable def primeAt {m : ℕ} (i : Fin m) (b : Bool) : ℕ :=
  Nat.nth Nat.Prime (2*i.val + (if b then 2 else 1))

private theorem primeAt_prime {m : ℕ} (i : Fin m) (b : Bool) : (primeAt i b).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _

private theorem primeAt_coprime {m : ℕ} {i j : Fin m} {b c : Bool} (hne : (i,b) ≠ (j,c)) :
    (primeAt i b).Coprime (primeAt j c) := by
  apply (Nat.coprime_primes (primeAt_prime ..) (primeAt_prime ..)).mpr
  intro h
  have eq := (Nat.nth_strictMono Nat.infinite_setOf_prime).injective h
  change 2*i.val+(if b then 2 else 1) = 2*j.val+(if c then 2 else 1) at eq
  apply hne
  cases b <;> cases c <;> simp at eq ⊢ <;> first | exact Fin.ext (by omega) | omega

private noncomputable def radicand {m : ℕ} (i : Fin m) : Option Bool → ℕ
  | none => primeAt i false
  | some false => primeAt i true
  | some true => primeAt i false * primeAt i true

private theorem factors {m : ℕ} (i : Fin m) (t : Option Bool) :
    1 < radicand i t ∧ Squarefree (radicand i t) := by
  have ha := primeAt_prime i false
  have hb := primeAt_prime i true
  have hcop : (primeAt i false).Coprime (primeAt i true) := primeAt_coprime (by simp)
  rcases t with _ | b
  · exact ⟨ha.one_lt, ha.prime.squarefree⟩
  · cases b
    · exact ⟨hb.one_lt, hb.prime.squarefree⟩
    · exact ⟨one_lt_mul_of_lt_of_le ha.one_lt hb.one_lt.le,
        (Nat.squarefree_mul hcop).mpr ⟨ha.prime.squarefree, hb.prime.squarefree⟩⟩

private theorem disjoint_factors {m : ℕ} (i j : Fin m) (h : i ≠ j) (s t : Option Bool) :
    (radicand i s).Coprime (radicand j t) := by
  have diff (b c : Bool) : (primeAt i b).Coprime (primeAt j c) := primeAt_coprime (by simp [h])
  have left (b : Bool) : (primeAt i b).Coprime (radicand j t) := by
    rcases t with _ | (_ | _)
    · exact diff b false
    · exact diff b true
    · exact (diff b false).mul_right (diff b true)
  rcases s with _ | (_ | _)
  · exact left false
  · exact left true
  · exact (left false).mul_left (left true)

private theorem residue_choice {m q : ℕ} [Fact q.Prime] (i : Fin m)
    (ha : (primeAt i false : ZMod q) ≠ 0) (hb : (primeAt i true : ZMod q) ≠ 0) :
    ∃ t, (radicand i t : ZMod q) ≠ 0 ∧ IsSquare (radicand i t : ZMod q) := by
  let a : ℤ := primeAt i false
  let b : ℤ := primeAt i true
  have ha' : (a : ZMod q) ≠ 0 := by simpa [a] using ha
  have hb' : (b : ZMod q) ≠ 0 := by simpa [b] using hb
  obtain hv | hv := legendreSym.eq_one_or_neg_one q ha'
  · exact ⟨none, ha, by simpa [a, radicand] using (legendreSym.eq_one_iff q ha').mp hv⟩
  obtain hw | hw := legendreSym.eq_one_or_neg_one q hb'
  · exact ⟨some false, hb, by simpa [b, radicand] using (legendreSym.eq_one_iff q hb').mp hw⟩
  have hab : ((a*b : ℤ) : ZMod q) ≠ 0 := by rw [Int.cast_mul]; exact mul_ne_zero ha' hb'
  have hs := (legendreSym.eq_one_iff q hab).mp (by rw [legendreSym.mul, hv, hw]; norm_num)
  exact ⟨some true, by simpa [a,b,radicand] using hab, by simpa [a,b,radicand] using hs⟩

/-- Proposition 3.2. One family works for all sufficiently large primes, and
each member consists of squarefree, pairwise coprime integers greater than one. -/
theorem exists_residue_family (m : ℕ) :
    ∃ F : Finset (Fin m → ℕ),
      (∀ p ∈ F, (∀ i, 1 < p i ∧ Squarefree (p i)) ∧ Pairwise (fun i j => (p i).Coprime (p j))) ∧
      ∀ᶠ q : ℕ in atTop, q.Prime → ∃ p ∈ F, ∀ i, (p i : ZMod q) ≠ 0 ∧ IsSquare (p i : ZMod q) := by
  classical
  let F := (univ : Finset (Fin m → Option Bool)).image (fun e i => radicand i (e i))
  refine ⟨F, ?_, ?_⟩
  · intro p hp
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨fun i => factors i (e i), fun i j hij => disjoint_factors i j hij _ _⟩
  · filter_upwards [eventually_gt_atTop (Nat.nth Nat.Prime (2*m+2))] with q hq
    intro primeq
    letI : Fact q.Prime := ⟨primeq⟩
    have good (i : Fin m) (b : Bool) : (primeAt i b : ZMod q) ≠ 0 := by
      have h : primeAt i b < q := (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone
        (show 2*i.val+(if b then 2 else 1) ≤ 2*m+2 by split <;> omega) |>.trans_lt hq
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (primeAt_prime i b).pos h
    choose e he using fun i : Fin m => residue_choice i (good i false) (good i true)
    exact ⟨_, Finset.mem_image.mpr ⟨e, mem_univ _, rfl⟩, he⟩

end Nikodym
