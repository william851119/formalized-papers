import KInversions.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KInversions

/-- The paper's inverse column formula, with the first rank and color numbered zero. -/
def readColumn {i k : ℕ} (a : Column i k) : Fin (i*k+1) :=
  ⟨i*a.1.1.val+a.1.2.val, by
    have h := Nat.mul_le_mul_left i (show a.1.1.val+1 ≤ k from a.1.1.isLt)
    rw [Nat.mul_succ] at h
    have := a.1.2.isLt
    omega⟩

/-- Lemma 3. Positive entries use the quotient and remainder of (e-1),
implementing the ceiling in the printed definition. -/
def writeColumn {i k : ℕ} (hk : 0<k) (e : Fin (i*k+1)) : Column i k := by
  by_cases z : e.val=0
  · exact ⟨(⟨0,hk⟩,⟨0,by omega⟩),fun _ => rfl⟩
  · have ei := e.isLt
    have ip : 0<i := by
      by_contra! hi
      have iz : i=0 := by omega
      have t : i*k=0 := by simp [iz]
      omega
    have q : (e.val-1)/i < k := (Nat.div_lt_iff_lt_mul ip).mpr (by rw [Nat.mul_comm k i]; omega)
    have r := Nat.mod_lt (e.val-1) ip
    exact ⟨(⟨(e.val-1)/i,q⟩,⟨(e.val-1)%i+1,by omega⟩),fun zero => False.elim (Nat.succ_ne_zero _ zero)⟩

theorem read_write {i k : ℕ} (hk : 0<k) (e : Fin (i*k+1)) :
    readColumn (writeColumn hk e) = e := by
  apply Fin.ext
  unfold writeColumn
  split
  · rename_i h
    simp [readColumn,h]
  · rename_i h
    change i*((e.val-1)/i)+((e.val-1)%i+1) = e.val
    have := Nat.mod_add_div (e.val-1) i
    omega

private theorem read_strict {i k : ℕ} {a b : Column i k} (h : a.1.1.val < b.1.1.val) :
    (readColumn a).val < (readColumn b).val := by
  have pos : 0 < b.1.2.val := by by_contra! z; have := b.2 (by omega); omega
  have h1 := Nat.mul_le_mul_left i h
  rw [Nat.mul_succ] at h1
  have := a.1.2.isLt
  change i*a.1.1.val+a.1.2.val < i*b.1.1.val+b.1.2.val
  omega

theorem readColumn_injective (i k : ℕ) : Function.Injective (@readColumn i k) := by
  intro a b h
  have v := congrArg Fin.val h
  have eqc : a.1.1.val=b.1.1.val := by
    rcases lt_trichotomy a.1.1.val b.1.1.val with lt|eq|gt
    · have := read_strict lt; omega
    · exact eq
    · have := read_strict gt; omega
  have eqb : a.1.2.val=b.1.2.val := by
    change i*a.1.1.val+a.1.2.val=i*b.1.1.val+b.1.2.val at v
    rw [eqc] at v
    omega
  exact Subtype.ext (Prod.ext (Fin.ext eqc) (Fin.ext eqb))

/-- Lemma 5. The bijection is applied separately in every column. -/
def phi {n k : ℕ} (hk : 0<k) : InvSeq n k ≃ ArrayCode n k where
  toFun e i := writeColumn hk (e i)
  invFun a i := readColumn (a i)
  left_inv e := funext fun i => read_write hk (e i)
  right_inv a := funext fun i => readColumn_injective _ _ (read_write hk (readColumn (a i)))

private theorem column_ascent {i k : ℕ} (a : Column i k) (b : Column (i+1) k) :
    (readColumn a).val*((i+1)*k+1) < (readColumn b).val*(i*k+1) ↔
      LexAsc a.1.1.val a.1.2.val b.1.1.val b.1.2.val := by
  let c := a.1.1.val
  let c' := b.1.1.val
  let r := a.1.2.val
  let s := b.1.2.val
  let D := i*k+1
  let E := (i+1)*k+1
  have ci : c<k := a.1.1.isLt
  have ci' : c'<k := b.1.1.isLt
  have rle : r≤i := Nat.le_of_lt_succ a.1.2.isLt
  have sle : s≤i+1 := Nat.le_of_lt_succ b.1.2.isLt
  have rpos : c≠0 → 0<r := fun h => Nat.pos_of_ne_zero (fun z => h (a.2 z))
  have spos : c'≠0 → 0<s := fun h => Nat.pos_of_ne_zero (fun z => h (b.2 z))
  have Dpos : 0<D := Nat.zero_lt_succ _
  have Epos : 0<E := Nat.zero_lt_succ _
  have id (z : ℕ) : (i+1)*z*D = i*z*E+z := by dsimp [D,E]; ring
  have Ek : k<E := by dsimp [E]; nlinarith [Nat.zero_le (i*k)]
  have ed : E=D+k := by dsimp [D,E]; ring
  change (i*c+r)*E < ((i+1)*c'+s)*D ↔ c<c' ∨ c=c' ∧ r<s
  rcases lt_trichotomy c c' with low|eq|high
  · have h := Nat.mul_le_mul_left i low
    rw [Nat.mul_succ] at h
    have bound := Nat.mul_le_mul_right E (show i*c+r ≤ i*c' by omega)
    have sp := spos (by omega)
    rw [Nat.add_mul ((i+1)*c') s D,id]
    exact iff_of_true (by have := Nat.mul_pos sp Dpos; omega) (Or.inl low)
  · rw [←eq]
    rw [Nat.add_mul,Nat.add_mul,id]
    have kle : c ≤ k*r := by
      by_cases z : c=0
      · omega
      · have h := Nat.mul_le_mul_left k (rpos z)
        rw [Nat.mul_one] at h
        exact ci.le.trans h
    by_cases rr : r<s
    · have h := Nat.mul_le_mul_right D rr
      rw [Nat.succ_mul] at h
      have base : r*k < D := Nat.lt_succ_of_le (Nat.mul_le_mul_right k rle)
      constructor
      · exact fun _ => Or.inr ⟨rfl,rr⟩
      · intro _
        have key : r*E < s*D+c := by rw [ed,Nat.mul_add]; omega
        omega
    · have h := Nat.mul_le_mul_right D (Nat.le_of_not_gt rr)
      have base : s*D+c ≤ r*E := by rw [ed,Nat.mul_add r D k,Nat.mul_comm r k]; omega
      omega
  · have rp := rpos (by omega)
    have h := Nat.mul_le_mul_left (i+1) high
    rw [Nat.mul_succ] at h
    have ub := Nat.mul_le_mul_right D (show (i+1)*c'+s ≤ (i+1)*c by omega)
    have lb := Nat.mul_le_mul_right E (show i*c+1 ≤ i*c+r by omega)
    rw [id] at ub
    rw [Nat.add_mul,Nat.one_mul] at lb
    omega

theorem phi_ascSet {n k : ℕ} (hk : 0<k) (e : InvSeq n k) :
    invAscSet e = arrayAscSet (phi hk e) := by
  classical
  ext i
  simp only [invAscSet,arrayAscSet,mem_ascPositions]
  apply exists_congr
  intro j
  apply and_congr_right
  intro h
  cases i with | mk i hi =>
    cases j with | mk j hj =>
      change j=i+1 at h
      subst j
      simpa only [read_write,phi,Equiv.coe_fn_mk] using
        column_ascent (writeColumn hk (e ⟨i,hi⟩)) (writeColumn hk (e ⟨i+1,hj⟩))

theorem lemma5_sum {n k : ℕ} (hk : 0<k) {R : Type*} [CommSemiring R] (x : R) :
    (∑ e : InvSeq n k, x^(invAscSet e).card) = ∑ a : ArrayCode n k, x^(arrayAscSet a).card := by
  exact Fintype.sum_equiv (phi hk) _ _ (fun e => congrArg (fun s : Finset (Fin n) => x^s.card) (phi_ascSet hk e))

end KInversions
