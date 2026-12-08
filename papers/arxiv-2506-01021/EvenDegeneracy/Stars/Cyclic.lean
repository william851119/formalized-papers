import EvenDegeneracy.Stars.Observations
import Mathlib.Data.Nat.ModEq

namespace EvenDegeneracy.Stars.Side
open Finset Random
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s N : ℕ} (D : Side V s N)

/-- Every query at a given center is one whole number of cycles before its
last query. Indices here start at zero. -/
theorem visits_backwards {v : V} (existsVisit : (D.visits v).Nonempty) (j : Fin N) :
    j∈D.visits v ↔ ∃ t : ℕ, ((D.visits v).max' existsVisit).val=j.val+s*t := by
  let m := (D.visits v).max' existsVisit
  have mVisit : m∈D.visits v := max'_mem (D.visits v) existsVisit
  have hm : D.queried m v := (mem_filter.mp mVisit).2
  constructor
  · intro hj
    have le := le_max' _ j hj
    have eq : j.val ≡ m.val [MOD s] := (mem_filter.mp hj).2.1.symm.trans hm.1 |> Nat.add_right_cancel
    exact (Nat.modEq_iff_exists_eq_add (show j.val≤m.val from le)).mp eq
  · rintro ⟨t,eq⟩
    change m.val = j.val+s*t at eq
    have le : j.val≤m.val := by omega
    have modEq := (Nat.modEq_iff_exists_eq_add le).mpr ⟨t,eq⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _,hm.1.trans ?_,?_⟩
    · rw [show m.val%s=j.val%s from modEq.symm]
    · apply (D.mem_remaining).mpr
      exact fun i hi => (D.mem_remaining.mp hm.2) i (hi.trans_le le)

/-- Observation 5.9, with m the actual removal index of the center. -/
theorem observation5_9 (m j : Fin N) :
    j∈D.visits (D.removed m) ↔ ∃ t : ℕ, m.val=j.val+s*t := by
  rw [D.visit_removed]
  constructor
  · exact fun ⟨eq,le⟩ => (Nat.modEq_iff_exists_eq_add le).mp eq
  · intro h
    obtain ⟨t,eq⟩ := h
    have le : j.val≤m.val := by omega
    exact ⟨(Nat.modEq_iff_exists_eq_add le).mpr ⟨t,eq⟩,le⟩

/-- Observation 5.10, with the last queried index in the block attained
among the actual visits. -/
theorem observation5_10 {v : V} (keep : v∈D.kept) (active : 0<D.block v) (sn : s≤N) :
    ∃ m : Fin N, D.block v=m.val%s+1 ∧
      (∀ j : Fin N,D.block v=j.val%s+1 → j≤m) ∧
      ∀ j : Fin N,j∈D.visits v ↔ ∃ t : ℕ,m.val=j.val+s*t := by
  have existsVisit := D.visit_exists active sn
  refine ⟨(D.visits v).max' existsVisit,(D.visit_kept keep _).mp (max'_mem ..),?_,D.visits_backwards existsVisit⟩
  exact fun j eq => le_max' _ j ((D.visit_kept keep j).mpr eq)

def backwardsRow (m : Fin N) (v : V) (t : ℕ) :=
  star v (D.remaining (m.val-t*s))

theorem backwards_mono (m : Fin N) (v : V) : Monotone (D.backwardsRow m v) := by
  intro i j le e h
  have inc : D.remaining (m.val-i*s) ⊆ D.remaining (m.val-j*s) := by
    intro u mem
    have lt := Nat.mul_le_mul_right s le
    exact D.mem_remaining.mpr fun n hn => D.mem_remaining.mp mem n (by omega)
  simp only [backwardsRow,star,mem_row] at h ⊢
  rcases h with h|h
  · exact Or.inl ⟨h.1,inc h.2⟩
  · exact Or.inr ⟨h.1,inc h.2⟩

def differenceRow (m : Fin N) (v : V) : ℕ→Finset (Pair V)
  | 0 => D.backwardsRow m v 0
  | t+1 => D.backwardsRow m v (t+1) \ D.backwardsRow m v t

/-- Observation 5.11. Taking consecutive differences is an invertible
change of the information in the family of nested star parities. -/
theorem observation5_11 (m : Fin N) (v : V) (X Y : Pair V→Bit) (r : ℕ) :
    (∀t≤r,parity X (D.backwardsRow m v t)=parity Y (D.backwardsRow m v t)) ↔
      (∀t≤r,parity X (D.differenceRow m v t)=parity Y (D.differenceRow m v t)) := by
  have next (Z : Pair V→Bit) (j : ℕ) :
      parity Z (D.differenceRow m v (j+1))+parity Z (D.backwardsRow m v j) =
        parity Z (D.backwardsRow m v (j+1)) :=
    sum_sdiff (D.backwards_mono m v (Nat.le_succ j))
  constructor
  · intro eq t ht
    cases t with
    | zero => exact eq 0 ht
    | succ j =>
      have a := next X j
      rw [eq j (by omega),eq (j+1) ht,←next Y j] at a
      exact add_right_cancel a
  · intro eq t ht
    induction t with
    | zero => exact eq 0 ht
    | succ j ih => rw [←next X j,←next Y j,eq (j+1) ht,ih (by omega)]

end
end EvenDegeneracy.Stars.Side
