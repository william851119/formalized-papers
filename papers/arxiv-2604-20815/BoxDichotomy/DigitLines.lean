import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

namespace BoxDichotomy.DigitLines
open Finset
variable {q h : ℕ}

/-- A word is written in base q, with the first coordinate least significant. -/
def code (q : ℕ) : {h : ℕ} → (Fin h→Fin q) → ℕ
  | 0,_ => 0
  | _+1,w => (w 0).val+q*code q (Fin.tail w)

theorem code_lt (w : Fin h→Fin q) : code q w<q^h := by
  induction h with
  | zero => simp [code]
  | succ h ih =>
    rw [code,pow_succ']
    have more := Nat.mul_le_mul_left q (Nat.succ_le_of_lt (ih (Fin.tail w)))
    have first := (w 0).isLt
    rw [Nat.mul_succ] at more
    omega

private theorem code_div (hq : 0<q) (w : Fin (h+1)→Fin q) :
    code q w/q=code q (Fin.tail w) := by
  rw [code,Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt (w 0).isLt,zero_add]

private theorem code_mod (w : Fin (h+1)→Fin q) : code q w%q=(w 0).val := by
  rw [code,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (w 0).isLt]

theorem code_inj (hq : 0<q) : Function.Injective (code q (h:=h)) := by
  induction h with
  | zero => exact fun _ _ _=>Subsingleton.elim _ _
  | succ h ih =>
    intro w v eq
    have a := congrArg (·%q) eq
    have b := congrArg (·/q) eq
    simp only [code_mod] at a
    simp only [code_div hq] at b
    have tail := ih b
    exact funext (Fin.cases (Fin.ext a) (congrFun tail))

/-- Two integers occupy the same q-adic block of width q^k precisely when all
digits above that block agree. -/
theorem same_block (hq : 0<q) (k : ℕ) (w v : Fin h→Fin q) :
    code q w/q^k=code q v/q^k ↔ ∀ i : Fin h, k≤i.val → w i=v i := by
  induction k generalizing h with
  | zero => simp [funext_iff,(code_inj hq).eq_iff]
  | succ k ih =>
    cases h with
    | zero => simp [code]
    | succ h =>
      rw [pow_succ',←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,code_div hq,code_div hq,ih]
      constructor
      · intro eq i
        induction i using Fin.cases with
        | zero => simp
        | succ i => exact fun hs=>eq i (by simpa using hs)
      · intro eq i hs
        exact eq i.succ (by simpa using hs)

abbrev Word (h : ℕ) := Fin (h+1) → Fin (h+1)
abbrev Line (h : ℕ) := Fin (h+1) × (Fin h→Fin (h+1))

theorem word_card (h : ℕ) : Fintype.card (Word h)=(h+1)^(h+1) := by simp [Word]
theorem line_card (h : ℕ) : Fintype.card (Line h)=(h+1)^(h+1) := by simp [Line,pow_succ',Fintype.card_prod]

def lineThrough (w : Word h) (i : Fin (h+1)) : Line h := (i,w ∘ i.succAbove)
def hits (w : Word h) (s : Line h) := ∀j,w (s.1.succAbove j)=s.2 j

theorem hit_iff (w : Word h) (s : Line h) : hits w s ↔ s=lineThrough w s.1 := by
  rcases s with ⟨i,b⟩
  constructor
  · intro agree
    exact Prod.ext rfl (funext (fun j=>(agree j).symm))
  · intro eq j
    exact (congrFun (congrArg Prod.snd eq) j).symm

/-- Distinct digit words determine at most one coordinate line. -/
theorem no_square {w v : Word h} {s t : Line h} (diff : w≠v)
    (ws : hits w s) (vs : hits v s) (wt : hits w t) (vt : hits v t) : s=t := by
  have same : s.1=t.1 := by
    by_contra no
    apply diff
    funext i
    by_cases hi : i=s.1
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq (hi ▸ no)
      exact (wt j).trans (vt j).symm
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
      exact (ws j).trans (vs j).symm
  exact ((hit_iff w s).mp ws).trans ((congrArg (lineThrough w) same).trans ((hit_iff w t).mp wt).symm)

end BoxDichotomy.DigitLines
