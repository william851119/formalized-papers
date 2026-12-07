import KInversions.Polynomial
import KInversions.RankCounts
import Mathlib.Data.Fin.Rev

namespace KInversions
open Finset
variable {n : ℕ}

/-- The ordinary inversion table θ is obtained by complementing each initial
rank. The i-th coordinate counts earlier, greater permutation entries. -/
def thetaEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃ InvSeq n 1 :=
  (rankEquiv n).symm.trans (Equiv.piCongrRight fun (i : Fin n) =>
    Fin.revPerm.trans (finCongr (by simp : i.val+1=i.val*1+1)))

theorem theta_val (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (thetaEquiv n π i).val=i.val-(permutationRanks π i).val := by
  change i.val+1-((permutationRanks π i).val+1)=_
  omega

theorem theta_countGreater (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (thetaEquiv n π i).val = (univ.filter (fun j => j < i ∧ π i<π j)).card := by
  classical
  have left : (Iio i).filter (fun j => π j<π i)=univ.filter (fun j => j < i ∧ π j<π i) := by ext; simp
  have right : (Iio i).filter (fun j => ¬π j<π i)=univ.filter (fun j => j < i ∧ π i<π j) := by
    ext j
    simp only [mem_filter,mem_Iio,mem_univ,true_and,and_congr_right_iff,not_lt]
    intro h
    exact le_iff_lt_or_eq.trans (or_iff_left (π.injective.ne h.ne'))
  have cnt := card_filter_add_card_filter_not (s:=Iio i) (fun j => π j<π i)
  rw [left,right,Fin.card_Iio] at cnt
  rw [theta_val,permutationRank_countLess]
  omega

/-- Positions at which the inversion count takes its maximal possible value. -/
def maxEntrySet (e : InvSeq n 1) : Finset (Fin n) := univ.filter (fun i => (e i).val=i.val)

theorem theta_maxEntrySet (π : Equiv.Perm (Fin n)) :
    maxEntrySet (thetaEquiv n π)=leftMinSet π := by
  ext i
  rw [maxEntrySet,mem_filter,mem_leftMinSet,and_iff_right (mem_univ _),theta_val]
  have zero := rankPerm_leftMin (permutationRanks π) i
  rw [rankPerm_permutationRanks] at zero
  have bound := (permutationRanks π i).isLt
  rw [zero]
  omega

/-- The weak comparison in Proposition 1 includes equal neighboring inversion
entries and corresponds to a strict ascent of the permutation. -/
theorem theta_rise {π : Equiv.Perm (Fin n)} {i j : Fin n} (adj : j.val=i.val+1) :
    π i<π j ↔ (thetaEquiv n π j).val≤(thetaEquiv n π i).val := by
  have atRank := rankPerm_adjacent (permutationRanks π) i j adj
  rw [rankPerm_permutationRanks] at atRank
  rw [atRank,theta_val,theta_val]
  have hi := (permutationRanks π i).isLt
  have hj := (permutationRanks π j).isLt
  omega

private theorem normalized_one {a b i : ℕ} (ha : a≤ i) :
    a*(i+2)<b*(i+1) ↔ a<b := by
  constructor
  · intro h
    by_contra! fail
    have := Nat.mul_le_mul_right (i+1) fail
    nlinarith
  · intro h
    have lo := Nat.mul_le_mul_right (i+1) (show a+1≤b from h)
    nlinarith

private def adjacentPositions (n : ℕ) : Finset (Fin n) := univ.filter (fun i => i.val+1<n)

private theorem adjacentPositions_card (n : ℕ) : (adjacentPositions n).card=n-1 := by
  cases n with
  | zero => simp [adjacentPositions]
  | succ n =>
    have eq : adjacentPositions (n+1)=Iio (Fin.last n) := by
      ext i
      simp only [adjacentPositions,mem_filter,mem_univ,true_and,mem_Iio,Fin.lt_def,Fin.val_last]
      omega
    rw [eq,Fin.card_Iio]
    simp

private theorem position_iff {r : Fin n → Fin n → Prop} {i j : Fin n} (hj : j.val=i.val+1) :
    i∈ascPositions r ↔ r i j := by
  rw [mem_ascPositions]
  constructor
  · rintro ⟨l,eq,h⟩
    have same : l=j := Fin.ext (eq.trans hj.symm)
    simpa [same] using h
  · intro h; exact ⟨j,hj,h⟩

theorem theta_complement_ascents (π : Equiv.Perm (Fin n)) :
    (permAscSet π).card=n-1-(invAscSet (thetaEquiv n π)).card := by
  let e := thetaEquiv n π
  have sub {r : Fin n → Fin n → Prop} : ascPositions r⊆adjacentPositions n := by
    intro i h
    obtain ⟨j,eq,_⟩ := mem_ascPositions.mp h
    exact mem_filter.mpr ⟨mem_univ _,eq.symm.trans_lt j.isLt⟩
  have eq : permAscSet π=adjacentPositions n \ invAscSet e := by
    ext i
    rw [mem_sdiff]
    by_cases adj : i.val+1<n
    · let j : Fin n := ⟨i.val+1,adj⟩
      have ok : i∈adjacentPositions n := mem_filter.mpr ⟨mem_univ _,adj⟩
      rw [and_iff_right ok,permAscSet,invAscSet,position_iff (j:=j) rfl,position_iff (j:=j) rfl]
      change π i<π j ↔ ¬ (e i).val*(j.val*1+1)<(e j).val*(i.val*1+1)
      have hi := (e i).isLt
      simp only [mul_one] at hi ⊢
      have eb : (e i).val≤ i.val := by omega
      change π i<π j ↔ ¬ (e i).val*(i.val+2)<(e j).val*(i.val+1)
      rw [normalized_one eb,not_lt]
      exact theta_rise rfl
    · have impossible : i∉adjacentPositions n := fun hi => adj (mem_filter.mp hi).2
      exact iff_of_false (fun hi => impossible (sub hi)) (fun h => impossible h.1)
  rw [eq,card_sdiff_of_subset (show invAscSet e⊆adjacentPositions n from sub),adjacentPositions_card]

/-- Proposition 1, with maximum coordinates counted in the ordinary inversion
table and the complementary number of adjacent ascents. -/
theorem proposition1 (n : ℕ) {k : ℕ} (hk : 0<k) {R : Type*} [CommSemiring R] (x : R) :
    (∑ e : InvSeq n k, x^(invAscSet e).card) =
    ∑ e : InvSeq n 1, x^(n-1-(invAscSet e).card)*(k:R)^(n-(maxEntrySet e).card) := by
  rw [equation2 hk]
  apply Fintype.sum_equiv (thetaEquiv n)
  intro π
  rw [theta_complement_ascents,theta_maxEntrySet]

end KInversions
