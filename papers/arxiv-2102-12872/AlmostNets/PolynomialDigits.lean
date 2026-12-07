import AlmostNets.PolySpace
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace AlmostNets
open Polynomial
open scoped Classical
noncomputable section

private def splitDigits {A : Type*} (t : ℕ) :
    (Fin (t+1) → A) ≃ A × (Fin t → A) where
  toFun x := (x 0,Fin.tail x)
  invFun x := Fin.cons x.1 x.2
  left_inv x := Fin.cons_self_tail x
  right_inv x := by ext <;> simp [Fin.tail]

/-- Encode a string with the entry at zero as its most significant digit. -/
def alphabetCode (q : ℕ) [NeZero q] : (t : ℕ) → (Fin t → ZMod q) ≃ Fin (q^t)
  | 0 => (Equiv.ofUnique _ (Fin 1)).trans (finCongr (pow_zero q).symm)
  | t+1 =>
    (splitDigits t).trans (((ZMod.finEquiv q).symm.toEquiv.prodCongr (alphabetCode q t)).trans
      (finProdFinEquiv.trans (finCongr (pow_succ' q t).symm)))

@[simp] theorem alphabetCode_zero (q : ℕ) [NeZero q] (t : ℕ) :
    (alphabetCode q t (fun _ => 0)).val = 0 := by
  induction t with
  | zero => have h := (alphabetCode q 0 (fun _ => 0)).isLt; simp only [pow_zero] at h; omega
  | succ t ih =>
    change (alphabetCode q t (fun _ : Fin t => (0 : ZMod q))).val +
      q^t * (((ZMod.finEquiv q).symm 0):ℕ) = 0
    rw [ih, map_zero]; simp

/-- A digit polynomial of degree less than t, evaluated in its source digit order. -/
def digitCode (q t : ℕ) [NeZero q] : degreeLT (ZMod q) t ≃ Fin (q^t) :=
  (degreeLTEquiv (ZMod q) t).toEquiv.trans (alphabetCode q t)

theorem digitCode_zero (q t : ℕ) [NeZero q] : (digitCode q t 0).val=0 := by
  change (alphabetCode q t ((degreeLTEquiv (ZMod q) t) 0)).val=0
  rw [map_zero]
  exact alphabetCode_zero q t

variable {q t : ℕ} [Fact q.Prime]

/-- Each coordinate polynomial only needs to have the indicated positive degree
for its base expansion. Coprimality is used when coordinates are combined. -/
structure Radix (q t : ℕ) [Fact q.Prime] where
  polynomial : Poly q
  nonzero : polynomial≠0
  degree_eq : polynomial.natDegree=t
  positive : 0<t

namespace Radix
variable (p : Radix q t)

theorem degree_poly : p.polynomial.degree=(t:WithBot ℕ) := by
  rw [degree_eq_natDegree p.nonzero,p.degree_eq]

def remDigit (f : Poly q) : degreeLT (ZMod q) t :=
  ⟨f%p.polynomial,mem_degreeLT.mpr ((degree_mod_lt f p.nonzero).trans_eq p.degree_poly)⟩

def digit (f : Poly q) : Fin (q^t) := digitCode q t (p.remDigit f)

@[simp] theorem digit_zero : (p.digit 0).val=0 := by
  have e : p.remDigit 0=0 := by apply Subtype.ext; simp [remDigit]
  simp [digit,e,digitCode_zero]

/-- Concatenate the first k blocks of t coefficients of the p-adic expansion. -/
def blockPrefix (p : Radix q t) : ℕ → Poly q → ℕ
  | 0,_ => 0
  | k+1,f => (p.digit f).val*(q^t)^k + p.blockPrefix k (f/p.polynomial)

theorem prefix_lt (k : ℕ) (f : Poly q) : p.blockPrefix k f < (q^t)^k := by
  induction k generalizing f with
  | zero => simp [blockPrefix]
  | succ k ih =>
    calc
      _ < ((p.digit f).val+1)*(q^t)^k := by
        rw [blockPrefix,add_mul,one_mul]
        exact Nat.add_lt_add_left (ih _) _
      _ ≤ (q^t)^(k+1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ (p.digit f).isLt

def fractionAux (p : Radix q t) : ℕ → Poly q → ℝ
  | 0,_ => 0
  | k+1,f => ((p.digit f).val+p.fractionAux k (f/p.polynomial))/(q^t:ℝ)

@[simp] theorem fractionAux_zero (k : ℕ) : p.fractionAux k 0=0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [fractionAux,ih]

theorem fractionAux_mem (k : ℕ) (f : Poly q) : p.fractionAux k f ∈ Set.Ico 0 1 := by
  have qp : (0:ℝ)<q := by exact_mod_cast (Fact.out : q.Prime).pos
  induction k generalizing f with
  | zero => exact ⟨le_rfl,zero_lt_one⟩
  | succ k ih =>
    obtain ⟨lo,hi⟩ := ih (f/p.polynomial)
    have lt : ((p.digit f).val:ℝ)+1 ≤ (q:ℝ)^t := by exact_mod_cast (p.digit f).isLt
    exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) lo) (by positivity),
      (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem fractionAux_stable {k : ℕ} (f : Poly q) (h : f.degree < k) :
    p.fractionAux (k+1) f=p.fractionAux k f := by
  induction k generalizing f with
  | zero =>
    have z : f=0 := by
      by_contra ne
      rw [degree_eq_natDegree ne] at h
      exact Nat.not_lt_zero _ (by exact_mod_cast h)
    simp [z]
  | succ k ih =>
    by_cases fz : f=0
    · simp [fz]
    · have hd := degree_div_lt fz (q:=p.polynomial) (by rw [p.degree_poly]; exact_mod_cast p.positive)
      have le : f.degree≤(k:WithBot ℕ) := by
        rw [degree_eq_natDegree fz] at h ⊢
        exact_mod_cast (by exact Nat.le_of_lt_succ (by exact_mod_cast h) : f.natDegree≤k)
      change (_+p.fractionAux (k+1) (f/p.polynomial))/_ = (_+p.fractionAux k (f/p.polynomial))/_
      rw [ih _ (hd.trans_le le)]

/-- The real point defined by the finite p-adic coefficient expansion. -/
def coordinate (f : Poly q) : ℝ := p.fractionAux (f.natDegree+1) f

theorem coordinate_mem (f : Poly q) : p.coordinate f ∈ Set.Ico 0 1 := p.fractionAux_mem ..

theorem coordinate_eq_aux (f : Poly q) (k : ℕ) (h : f.natDegree+1≤k) :
    p.coordinate f=p.fractionAux k f := by
  induction k,h using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [p.fractionAux_stable f (degree_le_natDegree.trans_lt (by exact_mod_cast (show f.natDegree < k by omega))),←ih]

theorem coordinate_step (f : Poly q) :
    p.coordinate f=((p.digit f).val+p.coordinate (f/p.polynomial))/(q^t:ℝ) := by
  let k := f.natDegree+(f/p.polynomial).natDegree+1
  rw [p.coordinate_eq_aux f (k+1) (by dsimp [k]; omega),
    p.coordinate_eq_aux (f/p.polynomial) k (by dsimp [k]; omega)]
  rfl

theorem coordinate_prefix (k : ℕ) (f : Poly q) :
    (p.blockPrefix k f:ℝ) ≤ p.coordinate f*((q:ℝ)^t)^k ∧
    p.coordinate f*((q:ℝ)^t)^k < (p.blockPrefix k f:ℝ)+1 := by
  have qp : (0:ℝ)<q := by exact_mod_cast (Fact.out : q.Prime).pos
  induction k generalizing f with
  | zero => simpa [blockPrefix] using p.coordinate_mem f
  | succ k ih =>
    obtain ⟨lo,hi⟩ := ih (f/p.polynomial)
    rw [p.coordinate_step f,blockPrefix,pow_succ',Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
      ←mul_assoc,div_mul_cancel₀ _ (by positivity), add_mul]
    constructor <;> linarith

theorem coordinate_cell {k a : ℕ} (f : Poly q) :
    p.coordinate f ∈ Set.Ico ((a:ℝ)/((q:ℝ)^t)^k) (((a:ℝ)+1)/((q:ℝ)^t)^k) ↔
      p.blockPrefix k f=a := by
  have qp : (0:ℝ)<q := by exact_mod_cast (Fact.out : q.Prime).pos
  obtain ⟨lo,hi⟩ := p.coordinate_prefix k f
  rw [Set.mem_Ico,div_le_iff₀ (by positivity), lt_div_iff₀ (by positivity)]
  constructor
  · rintro ⟨a₀,a₁⟩
    have b : p.blockPrefix k f < a+1 := by exact_mod_cast lo.trans_lt a₁
    have e : a < p.blockPrefix k f+1 := by exact_mod_cast a₀.trans_lt hi
    omega
  · rintro rfl
    exact ⟨lo,hi⟩

end Radix
end
end AlmostNets
