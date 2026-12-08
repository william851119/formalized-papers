import KKEntropy.MatchingCounts
import KKEntropy.HigherUpper
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Option

namespace KKEntropy.Higher
open Finset
noncomputable section
variable {d : ℕ} [NeZero d]

/-- On the finite vertices an edge receives the sum of its endpoints.
On the edge from infinity to a it receives twice a. -/
private def pairSum (P : Finset (Option (ZMod d))) : ZMod d :=
  let s := ∑ x ∈ P, x.getD 0
  if none∈P then s+s else s

def cyclicColor (d : ℕ) [NeZero d] : Coloring (Option (ZMod d)) d := fun E =>
  some ((ZMod.finEquiv d).symm (pairSum (univ\E)))

private theorem omitted_color (x y : Option (ZMod d)) (c : Fin d) :
    cyclicColor d (univ\({x,y}:Finset _))=some c ↔ pairSum {x,y}=ZMod.finEquiv d c := by
  simp only [cyclicColor,sdiff_sdiff_self_left,univ_inter,Option.some.injEq]
  exact (ZMod.finEquiv d).symm_apply_eq

omit [NeZero d] in
private theorem infinity_sum (a : ZMod d) :
    pairSum {none,some a}=a+a := by simp [pairSum]

omit [NeZero d] in
private theorem finite_sum (a b : ZMod d) (diff : a≠b) :
    pairSum {some a,some b}=a+b := by simp [pairSum,diff]

/-- For odd d the round-robin coloring of K_(d+1) gives a perfect matching for each sum. -/
theorem cyclic_perfect (odd : Odd d) : PerfectPairs (cyclicColor d) := by
  have inj : Function.Injective (fun a : ZMod d => a+a) := by
    intro a b eq
    apply sub_eq_zero.mp
    apply (ZMod.add_self_eq_zero_iff_eq_zero odd).mp
    change a+a=b+b at eq
    linear_combination eq
  intro c x
  let z := ZMod.finEquiv d c
  cases x with
  | none =>
    obtain ⟨a,ha⟩ := Finite.surjective_of_injective inj z
    refine ⟨some a,⟨by simp,(omitted_color ..).mpr ((infinity_sum a).trans ha)⟩,?_⟩
    intro y hy
    cases y with
    | none => exact (hy.1 rfl).elim
    | some b =>
      apply congrArg some
      apply inj
      exact ((infinity_sum b).symm.trans ((omitted_color ..).mp hy.2)).trans ha.symm
  | some a =>
    by_cases h : a+a=z
    · have edge : pairSum {some a,none}=a+a := by rw [pair_comm]; exact infinity_sum a
      refine ⟨none,⟨by simp,(omitted_color ..).mpr (edge.trans h)⟩,?_⟩
      intro y hy
      cases y with
      | none => rfl
      | some b =>
        have diff : a≠b := by intro ab; exact hy.1 (congrArg some ab.symm)
        have eq : a+b=a+a := (finite_sum a b diff).symm.trans (((omitted_color ..).mp hy.2).trans h.symm)
        exact (diff (add_left_cancel eq).symm).elim
    · let b := z-a
      have add : a+b=z := by dsimp [b]; abel
      have diff : a≠b := by intro ab; exact h (by simpa only [←ab] using add)
      refine ⟨some b,⟨by simpa using diff.symm,(omitted_color ..).mpr ((finite_sum a b diff).trans add)⟩,?_⟩
      intro y hy
      cases y with
      | none =>
        apply False.elim
        apply h
        have eq := (omitted_color ..).mp hy.2
        rwa [pair_comm,infinity_sum] at eq
      | some w =>
        have aw : a≠w := by intro aw; exact hy.1 (congrArg some aw.symm)
        have eq : a+w=a+b := (finite_sum a w aw).symm.trans (((omitted_color ..).mp hy.2).trans add.symm)
        exact congrArg some (add_left_cancel eq)

theorem cyclic_counts (odd : Odd d) :
    (∀ c, 2*(edges (cyclicColor d) c).card=d+1) ∧ (cliques (cyclicColor d)).card=d+1 :=
  matching_counts _ (cyclic_perfect odd) (NeZero.pos d) (by simp [ZMod.card])

/-- The odd-dimensional lower bound in Theorem 3.6. -/
theorem odd_bound (d : ℕ) (hd : 3≤d) (odd : Odd d) : (2:ℝ)^d/(d+1) ≤ κ d := by
  letI : NeZero d := ⟨by omega⟩
  obtain ⟨classes,clique⟩ := cyclic_counts odd
  have count (c : Fin d) : ((edges (cyclicColor d) c).card:ℝ)=((d:ℝ)+1)/2 := by
    have h : (2:ℝ)*(edges (cyclicColor d) c).card=d+1 := by exact_mod_cast classes c
    linarith
  have hratio : ratio (cyclicColor d)=2^d/(d+1) := by
    rw [ratio,clique]
    simp only [count,prod_const,card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one,div_pow]
    have nz : (d:ℝ)+1≠0 := by positivity
    field_simp [nz]
    rw [←pow_succ',show d-1+1=d by omega]
  apply le_csSup (ratios_bddAbove (by omega : 2≤d))
  refine ⟨Option (ZMod d),inferInstance,inferInstance,cyclicColor d,?_,hratio.symm⟩
  intro c
  apply card_pos.mp
  have := classes c
  omega

end
end KKEntropy.Higher
