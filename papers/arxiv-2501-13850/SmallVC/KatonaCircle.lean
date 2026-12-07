import SmallVC.Basic
import Mathlib.Combinatorics.KatonaCircle
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Abel

namespace SmallVC.Katona
open Finset
open scoped Classical
noncomputable section

/-- Two intersecting arcs of length k start less than k positions apart
in at least one of the two directions around the circle. -/
private theorem near_of_common {n k : ℕ} [NeZero n] {i j x : Fin n}
    (hx : (x-i).val < k) (hy : (x-j).val < k) :
    (j-i).val < k ∨ n-k < (j-i).val := by
  have he : (j-i)+(x-j)=x-i := by abel
  have hv := congrArg Fin.val he
  rw [Fin.val_add_eq_ite] at hv
  split at hv <;> omega

/-- Against one fixed arc, every possible intersecting start either lies
among the first k positions or pairs with one of them k positions away. -/
private theorem circle_bound {n k : ℕ} [NeZero n] (hn : 2*k ≤ n)
    (T : Finset (Fin n))
    (near : ∀ i ∈ T, ∀ j ∈ T, (j-i).val<k ∨ n-k<(j-i).val) :
    T.card ≤ k := by
  obtain he|⟨p,hp⟩ := T.eq_empty_or_nonempty
  · simp [he]
  let slot (j : Fin n) := if (j-p).val<k then (j-p).val else (j-p).val-(n-k)
  have sep {i j : Fin n} (hi : i ∈ T) (hj : j ∈ T)
      (low : (i-p).val<k) (high : k≤(j-p).val) :
      (i-p).val ≠ (j-p).val-(n-k) := by
    intro eq
    have strict : n-k < (j-p).val := (near p hp j hj).resolve_left (by omega)
    have order : i-p ≤ j-p := by change (i-p).val ≤ (j-p).val; omega
    have hv := Fin.sub_val_of_le order
    rw [show j-p-(i-p)=j-i by abel] at hv
    rcases near i hi j hj with h|h <;> omega
  calc
    T.card ≤ (range k).card := by
      apply card_le_card_of_injOn slot
      · intro j hj
        have := (j-p).isLt
        have := near p hp j hj
        simp only [mem_coe,mem_range,slot]
        split <;> omega
      · intro i hi j hj eq
        apply (Equiv.subRight p).injective
        apply Fin.ext
        change (i-p).val=(j-p).val
        by_cases h : (i-p).val<k <;> by_cases t : (j-p).val<k <;>
          simp only [slot,h,t,if_true,if_false] at eq
        · exact eq
        · exact (sep hi hj h (by omega) eq).elim
        · exact (sep hj hi t (by omega) eq.symm).elim
        · have := near p hp i hi
          have := near p hp j hj
          omega
    _ = k := card_range _

variable {α : Type*} [DecidableEq α] [Fintype α] [NeZero (Fintype.card α)]

private def shift (j : Fin (Fintype.card α)) : Numbering α ≃ Numbering α where
  toFun f := f.trans (Equiv.subRight j)
  invFun f := f.trans (Equiv.addRight j)
  left_inv f := by ext; simp
  right_inv f := by ext; simp

private def starts (F : Finset (Finset α)) (f : Numbering α) :
    Finset (Fin (Fintype.card α)) :=
  univ.filter fun j => ∃ A ∈ F, ((shift j) f).IsPrefix A

private theorem starts_bound {k : ℕ} {F : Finset (Finset α)} (un : Uniform F k)
    (inter : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) (hn : 2*k ≤ Fintype.card α)
    (f : Numbering α) : (starts F f).card ≤ k := by
  apply circle_bound hn
  intro i hi j hj
  obtain ⟨A,ha,pa⟩ := (mem_filter.mp hi).2
  obtain ⟨B,hb,pb⟩ := (mem_filter.mp hj).2
  obtain ⟨x,hx⟩ := inter A ha B hb
  obtain ⟨hx,hy⟩ := mem_inter.mp hx
  apply near_of_common (x:=f x)
  · simpa [shift,un A ha] using (pa x).mp hx
  · simpa [shift,un B hb] using (pb x).mp hy

private theorem numberings_at_start {k : ℕ} {F : Finset (Finset α)} (un : Uniform F k)
    (j : Fin (Fintype.card α)) :
    (univ.filter fun f : Numbering α => j ∈ starts F f).card
      = F.card * (k.factorial * (Fintype.card α-k).factorial) := by
  let G (A : Finset α) := (Numbering.prefixed A).map (shift j).symm.toEmbedding
  have memG (A : Finset α) (f : Numbering α) : f ∈ G A ↔ ((shift j) f).IsPrefix A := by
    simp [G,mem_map_equiv]
  have covers : (univ.filter fun f : Numbering α => j ∈ starts F f) = F.biUnion G := by
    ext f
    simp [starts,memG]
  have separate : (F : Set (Finset α)).PairwiseDisjoint G := by
    intro A ha B hb ne
    apply disjoint_left.mpr
    intro f hfa hfb
    have pa := (memG A f).mp hfa
    have pb := (memG B f).mp hfb
    exact ne (eq_of_subset_of_card_le
      (pa.subset_of_card_le_card pb (by rw [un A ha, un B hb])) (by rw [un A ha, un B hb]))
  rw [covers,card_biUnion separate]
  calc
    _ = ∑ _A ∈ F, k.factorial*(Fintype.card α-k).factorial := by
      apply sum_congr rfl
      intro A hA
      simp [G,Numbering.card_prefixed,un A hA]
    _ = _ := by simp

/-- Katona's circle proof of the Erdős–Ko–Rado bound for the positive
uniformities occurring in the empty-witness case. -/
theorem intersecting_bound {d : ℕ} {F : Finset (Finset α)} (un : Uniform F (d+1))
    (inter : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty)
    (hn : 2*(d+1) ≤ Fintype.card α) : F.card ≤ (Fintype.card α-1).choose d := by
  let n := Fintype.card α
  let k := d+1
  change 2*k ≤ n at hn
  have count := Finset.card_mul_le_card_mul
    (s:=univ) (t:=univ) (fun (j : Fin n) (f : Numbering α) => j ∈ starts F f)
    (fun j _ => (numberings_at_start un j).ge)
    (fun f _ => by simpa [bipartiteBelow] using starts_bound un inter hn f)
  simp only [card_univ,Fintype.card_fin,Fintype.card_numbering] at count
  change n * (F.card*(k.factorial*(n-k).factorial)) ≤ n.factorial * k at count
  have npos : 0<n := by dsimp [k] at hn; omega
  have kpos : 0<k := Nat.succ_pos d
  have chose := Nat.add_one_mul_choose_eq (n-1) d
  rw [show n-1+1=n by omega] at chose
  have fact := Nat.choose_mul_factorial_mul_factorial (show k≤n by omega)
  rw [←fact] at count
  have scaled : (n*F.card) * (k.factorial*(n-k).factorial) ≤
      (n*(n-1).choose d) * (k.factorial*(n-k).factorial) := by
    rw [chose]
    simpa only [k,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using count
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right scaled (by positivity)) npos

end
end SmallVC.Katona
