import Mathlib.Data.Real.Basic
import TightJoints.Structural.Hyperplanes

namespace TightJoints.Structural.Regulus
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1<p.2}
abbrev Joint (n : ℕ) := Pair n × Fin n
abbrev Line (n : ℕ) := Pair n ⊕ (Fin n × Fin n)

private def pairSet (p : Pair n) : (univ : Finset (Fin n)).powersetCard 2 :=
  ⟨{p.val.1,p.val.2},mem_powersetCard.mpr ⟨subset_univ _,by simp [p.property.ne]⟩⟩

theorem pair_card (n : ℕ) : Fintype.card (Pair n)=n.choose 2 := by
  have bij : Function.Bijective (pairSet (n:=n)) := by
    constructor
    · rintro ⟨⟨a,b⟩,ab⟩ ⟨⟨c,d⟩,cd⟩ eq
      have setEq : ({a,b} : Finset (Fin n))={c,d} := congrArg Subtype.val eq
      have ha : a=c ∨ a=d := by simpa [setEq] using (show a∈({c,d} : Finset (Fin n)) by rw [←setEq]; simp)
      have hb : b=c ∨ b=d := by simpa using (show b∈({c,d} : Finset (Fin n)) by rw [←setEq]; simp)
      apply Subtype.ext
      change a<b at ab; change c<d at cd
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | rfl | omega
    · intro S
      obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp (mem_powersetCard.mp S.property).2
      rcases lt_or_gt_of_ne ne with lt|lt
      · exact ⟨⟨(a,b),lt⟩,Subtype.ext eq.symm⟩
      · exact ⟨⟨(b,a),lt⟩,Subtype.ext (by simpa [pairSet,pair_comm] using eq.symm)⟩
  simpa using Fintype.card_congr (Equiv.ofBijective pairSet bij)

def slope (i : Fin n) : ℝ := (n+2:ℝ)^i.val
def offset (i : Fin n) : ℝ := slope i^2+(n+2:ℝ)^n
def level (k : Fin n) : ℝ := k.val+1
def ordinate (p : Pair n) : ℝ := -(slope p.val.1+slope p.val.2)
def height (p : Pair n) : ℝ := slope p.val.1*ordinate p+offset p.val.1

theorem slope_pos (i : Fin n) : 0<slope i := by dsimp [slope]; positivity
theorem level_pos (k : Fin n) : 0<level k := by dsimp [level]; positivity
theorem level_inj : Function.Injective (level (n:=n)) := fun _ _ eq => Fin.ext (Nat.cast_injective (R:=ℝ) (add_right_cancel eq))

theorem slope_gap {i j : Fin n} (ij : i<j) : (n+2:ℝ)*slope i≤slope j := by
  unfold slope
  rw [mul_comm,←pow_succ]
  exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n] : (1:ℝ)≤n+2) ij

theorem slope_strict : StrictMono (slope (n:=n)) := by
  intro i j ij
  have scale : 1<(n+2:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact (lt_mul_of_one_lt_left (slope_pos i) scale).trans_le (slope_gap ij)

theorem offset_pos (i : Fin n) : 0<offset i := by dsimp [offset]; positivity

theorem offset_inj : Function.Injective (offset (n:=n)) := by
  intro i j h
  apply slope_strict.injective
  have sq : slope i^2=slope j^2 := add_right_cancel h
  nlinarith [slope_pos i,slope_pos j,sq]

theorem slope_ne_offset (i j : Fin n) : slope i≠offset j := by
  have less : slope i<(n+2:ℝ)^n := pow_lt_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n] : (1:ℝ)<n+2) i.isLt
  exact (less.trans_le (le_add_of_nonneg_left (sq_nonneg _))).ne

theorem ordinate_inj : Function.Injective (ordinate (n:=n)) := by
  intro p q eq
  have sums : slope p.val.1+slope p.val.2=slope q.val.1+slope q.val.2 := neg_injective eq
  have less (p q : Pair n) (lt : p.val.2<q.val.2) :
      slope p.val.1+slope p.val.2 < slope q.val.1+slope q.val.2 := by
    have gap := slope_gap lt
    have first := slope_strict p.property
    nlinarith [slope_pos q.val.1,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (slope_pos p.val.2).le]
  have right : p.val.2=q.val.2 := le_antisymm
    (le_of_not_gt (fun lt => (less q p lt).ne sums.symm)) (le_of_not_gt (fun lt => (less p q lt).ne sums))
  rw [right] at sums
  exact Subtype.ext (Prod.ext (slope_strict.injective (add_right_cancel sums)) right)

theorem weighted_slope_inj : Function.Injective (fun a : Fin n×Fin n => level a.2*slope a.1) := by
  intro a b eq
  have sep (a b : Fin n×Fin n) (lt : a.1<b.1) : level a.2*slope a.1<level b.2*slope b.1 := by
    have upper : level a.2<(n+2:ℝ) := by
      have := (Nat.cast_lt (α:=ℝ)).mpr a.2.isLt
      dsimp [level]; linarith
    have lower : (1:ℝ)≤level b.2 := by dsimp [level]; linarith [Nat.cast_nonneg (α:=ℝ) b.2.val]
    exact (mul_lt_mul_of_pos_right upper (slope_pos _)).trans_le ((slope_gap lt).trans
      (le_mul_of_one_le_left (slope_pos _).le lower))
  have fst : a.1=b.1 := le_antisymm (le_of_not_gt (fun lt => (sep b a lt).ne eq.symm))
    (le_of_not_gt (fun lt => (sep a b lt).ne eq))
  change level a.2*slope a.1=level b.2*slope b.1 at eq
  rw [fst] at eq
  exact Prod.ext fst (level_inj (mul_right_cancel₀ (slope_pos _).ne' eq))

theorem height_right (p : Pair n) : height p=slope p.val.2*ordinate p+offset p.val.2 := by
  unfold height ordinate offset
  ring

theorem ordinate_unique (p : Pair n) (y : ℝ) :
    slope p.val.1*y+offset p.val.1=slope p.val.2*y+offset p.val.2 ↔ y=ordinate p := by
  constructor
  · intro h
    have eq := height_right p
    unfold height at eq
    have mul : (slope p.val.1-slope p.val.2)*(y-ordinate p)=0 := by linear_combination h-eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp mul).resolve_left (sub_ne_zero.mpr (slope_strict p.property).ne))
  · rintro rfl; exact height_right p

end
end TightJoints.Structural.Regulus
