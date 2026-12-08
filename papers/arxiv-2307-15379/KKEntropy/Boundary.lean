import KKEntropy.Distinct
import KKEntropy.Shadow

namespace KKEntropy

open Finset
open scoped Classical
noncomputable section

/-- This retains every empty case in which the displayed shadow inequality holds. -/
theorem Forbidding.theorem4_4_domain {V : Type*} [DecidableEq V] {d : ℕ} {c : ℕ→ℕ}
    (F : Forbidding V d c) (B : Finset (Finset V)) (hd : 0<d) (comp : ∀ S∈B,F.Compatible S)
    (disj : (B:Set (Finset V)).PairwiseDisjoint (fun S => F.tuples S d))
    {t : ℝ} (ht : (c (d-1):ℝ)≤t) (count : ((F.family B).card:ℝ)=∏ i∈range d,(t-c i)) :
    (∏ i∈range (d-1),(t-c i) ≤ ((F.shadow B (Nat.sub_le d 1)).card:ℝ)) ↔
      (F.family B).Nonempty ∨ ∏ i∈range (d-1),(t-c i)=0 := by
  classical
  by_cases ne : (F.family B).Nonempty
  · simp [ne,F.theorem4_4 B hd comp disj ne ht count]
  · have empty := not_nonempty_iff_eq_empty.mp ne
    simp only [Forbidding.shadow,empty,image_empty,card_empty,Nat.cast_zero,Finset.not_nonempty_empty,false_or]
    have nonneg : 0≤∏ i∈range (d-1),(t-c i) := by
      apply prod_nonneg
      intro i hi
      have bound := F.c_mono (Nat.le_of_lt (mem_range.mp hi)) (by omega : d-1<d)
      exact sub_nonneg.mpr ((Nat.cast_le.mpr bound).trans ht)
    exact ⟨fun le => le_antisymm le nonneg,fun e => e.le⟩

/-- The printed Theorem 4.4 at its empty endpoint: one compatible singleton
has no distinct ordered pair, while t=1 gives a shadow lower bound of one. -/
theorem theorem4_4_empty_boundary :
    let F := Distinct.system (Fin 1) 2
    let B : Finset (Finset (Fin 1)) := {univ}
    (∀ S∈B,F.Compatible S) ∧
      (B:Set (Finset (Fin 1))).PairwiseDisjoint (fun S => F.tuples S 2) ∧
      ((id (2-1 : ℕ):ℕ):ℝ)≤1 ∧
      ((F.family B).card:ℝ)=∏ i∈range 2,((1:ℝ)-(id i:ℕ)) ∧
      ((F.shadow B (Nat.sub_le 2 1)).card:ℝ) < ∏ i∈range 1,((1:ℝ)-(id i:ℕ)) := by
  classical
  let F := Distinct.system (Fin 1) 2
  have empty : F.tuples univ 2 = ∅ := by
    apply card_eq_zero.mp
    rw [F.card_tuples (Distinct.compatible 2 univ) (by omega)]
    simp [prod_range_succ]
  have emptyF : F.family {univ} = ∅ := by simp only [Forbidding.family,singleton_biUnion,empty]
  refine ⟨fun S _ => Distinct.compatible 2 S,?_,by norm_num,?_,?_⟩
  · simp
  · change ((F.family {univ}).card:ℝ)=_
    rw [emptyF]
    norm_num [prod_range_succ]
  · change ((F.shadow {univ} _).card:ℝ)<_
    rw [Forbidding.shadow,emptyF]
    norm_num

end
end KKEntropy
