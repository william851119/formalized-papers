import AlmostNets.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity

namespace AlmostNets
noncomputable section
open scoped Classical
open Finset
variable {q d : ℕ}

namespace BasicBox

def digit (B : BasicBox q d) (hq : 0 < q) (x : Point d) (j : Fin d) : Fin q :=
  ⟨⌊x j * (q : ℝ)^(B.depth j+1)⌋₊ % q, Nat.mod_lt _ hq⟩

def split (B : BasicBox q d) (I : Finset (Fin d)) (a : I → Fin q) : BasicBox q d where
  depth j := if j ∈ I then B.depth j + 1 else B.depth j
  address j := ⟨if hj : j ∈ I then (B.address j).val*q + (a ⟨j,hj⟩).val
      else (B.address j).val, by
    by_cases hj : j ∈ I
    · rw [dif_pos hj,if_pos hj,pow_succ]
      exact (Nat.add_lt_add_left (a ⟨j,hj⟩).isLt _).trans_le
        (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right q (B.address j).isLt)
    · simp [hj]⟩

theorem split_level (B : BasicBox q d) (I : Finset (Fin d)) (a : I → Fin q) :
    (B.split I a).level = B.level + I.card := by
  classical
  simp only [level,split]
  have step (j : Fin d) : (if j ∈ I then B.depth j+1 else B.depth j) =
      B.depth j + (if j ∈ I then 1 else 0) := by split_ifs <;> simp
  simp [step,Finset.sum_add_distrib]

private theorem mem_interval {x : ℝ} {A j : ℕ} (hq : 0 < q) (hx : 0 ≤ x) :
    x ∈ Set.Ico ((A : ℝ)/(q : ℝ)^j) (((A : ℝ)+1)/(q : ℝ)^j) ↔
      ⌊x*(q : ℝ)^j⌋₊ = A := by
  have pos : 0 < (q : ℝ)^j := pow_pos (Nat.cast_pos.mpr hq) _
  rw [Nat.floor_eq_iff (mul_nonneg hx pos.le)]
  exact and_congr (div_le_iff₀ pos) (lt_div_iff₀ pos)

private theorem splitDigit {x : ℝ} {A j : ℕ} (a : Fin q) (hq : 0 < q) :
    ⌊x*(q : ℝ)^(j+1)⌋₊ = A*q+a.val ↔
      ⌊x*(q : ℝ)^j⌋₊ = A ∧ ⌊x*(q : ℝ)^(j+1)⌋₊ % q = a.val := by
  let N := ⌊x*(q : ℝ)^(j+1)⌋₊
  have hdiv : N / q = ⌊x*(q : ℝ)^j⌋₊ := by
    dsimp [N]
    rw [pow_succ,← mul_assoc,Nat.mul_cast_floor_div_cancel hq.ne']
  change N = A*q+a.val ↔ _
  rw [← hdiv]
  constructor
  · rintro rfl'
    constructor
    · rw [rfl',Nat.mul_comm A q,Nat.mul_add_div hq,Nat.div_eq_of_lt a.isLt,Nat.add_zero]
    · change N % q = _
      rw [rfl',Nat.mul_comm A q,Nat.mul_add_mod,Nat.mod_eq_of_lt a.isLt]
  · rintro ⟨hd,hm⟩
    change N % q = a.val at hm
    rw [← hd,← hm,mul_comm,Nat.div_add_mod]

theorem mem_split (B : BasicBox q d) (I : Finset (Fin d)) (a : I → Fin q) (hq : 0<q)
    (x : Point d) (hx : ∀ j, 0 ≤ x j) :
    x ∈ (B.split I a).carrier ↔ x ∈ B.carrier ∧ (fun j : I ↦ B.digit hq x j) = a := by
  classical
  change (∀ j, _ ∈ Set.Ico _ _) ↔ (∀ j, _ ∈ Set.Ico _ _) ∧ _
  simp_rw [mem_interval hq (hx _)]
  have atMem (j : Fin d) (hj : j∈I) :
      ⌊x j*(q : ℝ)^(B.split I a).depth j⌋₊ = ((B.split I a).address j).val ↔
      ⌊x j*(q : ℝ)^B.depth j⌋₊ = (B.address j).val ∧ B.digit hq x j = a ⟨j,hj⟩ := by
    simpa [split,hj,digit,Fin.ext_iff] using
      (splitDigit (x := x j) (A := (B.address j).val) (j := B.depth j) (a ⟨j,hj⟩) hq)
  have atNon (j : Fin d) (hj : j∉I) :
      ⌊x j*(q : ℝ)^(B.split I a).depth j⌋₊ = ((B.split I a).address j).val ↔
      ⌊x j*(q : ℝ)^B.depth j⌋₊ = (B.address j).val := by simp [split,hj]
  constructor
  · intro h
    exact ⟨fun j ↦ if hj : j∈I then ((atMem j hj).mp (h j)).1 else (atNon j hj).mp (h j),
      funext fun j ↦ ((atMem j j.2).mp (h j)).2⟩
  · rintro ⟨hb,h⟩ j
    by_cases hj : j ∈ I
    · exact (atMem j hj).mpr ⟨hb j,congrFun h ⟨j,hj⟩⟩
    · exact (atNon j hj).mpr (hb j)

theorem count_split (B : BasicBox q d) (I : Finset (Fin d)) (a : I → Fin q) (hq : 0<q)
    (P : Finset (Point d)) (hc : ∀ x∈P, UnitCube x) :
    (B.split I a).count P = ((P.filter (·∈B.carrier)).filter
      (fun x ↦ (fun j : I ↦ B.digit hq x j) = a)).card := by
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter]
  by_cases h : x ∈ P
  · simp [h,B.mem_split I a hq x (fun j ↦ (hc x h j).1)]
  · simp [h]

theorem count_eq_sum (B : BasicBox q d) (I : Finset (Fin d)) (hq : 0<q)
    (P : Finset (Point d)) (hc : ∀ x∈P, UnitCube x) :
    B.count P = ∑ a : I → Fin q, (B.split I a).count P := by
  simp_rw [B.count_split I _ hq P hc]
  exact Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)

end BasicBox
end
end AlmostNets
