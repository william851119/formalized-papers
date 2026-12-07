import ConvexHoles.BinaryNet
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- The half-open dyadic interval specified by one binary prefix. -/
def Prefix.Contains (p : Prefix) (x : ℝ) : Prop :=
  (p.addr.val : ℝ) / 2^p.len ≤ x ∧ x < (p.addr.val + 1 : ℝ) / 2^p.len

/-- Definition 2, for a set of distinct points in the half-open unit cube. -/
structure ExactNet {s : ℕ} (P : Finset (Fin s → ℝ)) (t m : ℕ) : Prop where
  level : t ≤ m
  cube : ∀ x ∈ P, ∀ i, 0 ≤ x i ∧ x i < 1
  size : P.card = 2^m
  boxes : ∀ p : Fin s → Prefix, (∑ i, (p i).len) = m-t →
    (P.filter (fun x => ∀ i, (p i).Contains (x i))).card = 2^t

def binaryFraction (k m : ℕ) : ℝ := (k : ℝ) / 2^m

theorem binaryFraction_mem (p : Prefix) {m : ℕ} (h : p.len ≤ m) (k : ℕ) :
    p.Contains (binaryFraction k m) ↔
      p.addr.val * 2^(m-p.len) ≤ k ∧ k < (p.addr.val+1) * 2^(m-p.len) := by
  have fact : (2:ℝ)^m = 2^(m-p.len)*2^p.len := by
    rw [← pow_add, Nat.sub_add_cancel h]
  unfold Prefix.Contains binaryFraction
  rw [fact, div_le_div_iff₀ (by positivity) (by positivity),
    div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · rintro ⟨hl, hu⟩
    constructor
    · rw [← mul_assoc, mul_le_mul_iff_left₀ (by positivity)] at hl
      exact_mod_cast hl
    · rw [← mul_assoc, mul_lt_mul_iff_left₀ (by positivity)] at hu
      exact_mod_cast hu
  · rintro ⟨hl, hu⟩
    constructor
    · have : (p.addr.val:ℝ)*2^(m-p.len) ≤ (k:ℝ) := by exact_mod_cast hl
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right this (by positivity : 0≤(2:ℝ)^p.len)
    · have : (k:ℝ) < ((p.addr.val:ℝ)+1)*2^(m-p.len) := by exact_mod_cast hu
      simpa [mul_assoc] using mul_lt_mul_of_pos_right this (by positivity : 0<(2:ℝ)^p.len)

theorem word_mem_iff (p : Prefix) {m : ℕ} (h : p.len ≤ m) (w : BinaryWord m) :
    p.Contains (binaryFraction w.val m) ↔ w.val / 2^(m-p.len) = p.addr.val := by
  rw [binaryFraction_mem p h]
  have hn : 0 < 2^(m-p.len) := by positivity
  rw [← Nat.le_div_iff_mul_le hn, ← Nat.div_lt_iff_lt_mul hn]
  omega

/-- Coherent prescribed dyadic prefixes of the specified real sequence. Closed
  enclosing intervals allow either binary expansion at a dyadic endpoint. -/
structure BinaryExpansion (s : ℕ) where
  point : ℕ → Fin s → ℝ
  word : (m : ℕ) → ℕ → BinaryPoint s m
  coherent : ∀ {k m : ℕ}, k ≤ m → ∀ n i,
    (word m n i).val / 2^(m-k) = (word k n i).val
  cube : ∀ n i, 0 ≤ point n i ∧ point n i < 1
  encloses : ∀ m n i, binaryFraction (word m n i).val m ≤ point n i ∧
    point n i ≤ binaryFraction ((word m n i).val+1) m

def BinaryExpansion.trunc {s : ℕ} (X : BinaryExpansion s) (m n : ℕ) (i : Fin s) : ℝ :=
  binaryFraction (X.word m n i).val m

def digitBlock (a m : ℕ) : Finset ℕ := Ico (a*2^m) ((a+1)*2^m)

@[simp] theorem digitBlock_card (a m : ℕ) : (digitBlock a m).card = 2^m := by
  simp [digitBlock, Nat.add_mul]

/-- Definition 2, including every aligned block and the prescribed truncations. -/
def ExactSequence {s : ℕ} (X : BinaryExpansion s) (t : ℕ) : Prop :=
  ∀ a m : ℕ, t < m → ExactNet ((digitBlock a m).image (X.trunc m)) t m

private theorem trunc_mem_iff {s : ℕ} (X : BinaryExpansion s) (p : Prefix)
    {k m : ℕ} (hp : p.len ≤ k) (hm : k ≤ m) (n : ℕ) (i : Fin s) :
    p.Contains (X.trunc m n i) ↔ p.Contains (X.trunc k n i) := by
  rw [BinaryExpansion.trunc, BinaryExpansion.trunc, word_mem_iff _ (hp.trans hm),
    word_mem_iff _ hp, ← X.coherent hm, Nat.div_div_eq_div_mul, ←pow_add,
    show m-k+(k-p.len) = m-p.len by omega]

def sequenceLift {s : ℕ} (X : BinaryExpansion s) (m n : ℕ) : Fin (s+1) → ℝ :=
  Fin.cons (binaryFraction n m) (X.trunc m n)

private theorem lift_injective {s : ℕ} (X : BinaryExpansion s) (m : ℕ) :
    Function.Injective (sequenceLift X m) := by
  intro x y h
  have h0 := congrFun h 0
  simp [sequenceLift, binaryFraction] at h0
  exact h0

private theorem fraction_in_cube {m j : ℕ} (hj : j < 2^m) :
    0 ≤ binaryFraction j m ∧ binaryFraction j m < 1 := by
  refine ⟨by unfold binaryFraction; positivity, ?_⟩
  unfold binaryFraction
  rw [div_lt_one (by positivity)]
  exact_mod_cast hj

/-- Niederreiter–Xing, Lemma 1. The first coordinate places each aligned
  block in its own dyadic interval; the other coordinates use the chosen
  m-digit truncations. -/
theorem sequence_to_net {s t m : ℕ} {X : BinaryExpansion s}
    (seq : ExactSequence X t) (hm : t < m) :
    ExactNet ((range (2^m)).image (sequenceLift X m)) t m := by
  classical
  refine ⟨hm.le, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact Fin.cases (fraction_in_cube (mem_range.mp hj)) (fun i => fraction_in_cube (X.word m j i).isLt)
  · rw [card_image_of_injective _ (lift_injective X m), card_range]
  · intro p hp
    rw [filter_image, card_image_of_injective _ (lift_injective X m)]
    rw [Fin.sum_univ_succ] at hp
    let L := (p 0).len
    let k := m-L
    let a := (p 0).addr.val
    have hL : L ≤ m := by dsimp [L]; omega
    have hk : k ≤ m := Nat.sub_le ..
    have htk : t ≤ k := by dsimp [k,L]; omega
    have sum : (∑ i : Fin s, (p i.succ).len) = k-t := by dsimp [k,L]; omega
    have lengths (i : Fin s) : (p i.succ).len ≤ k := by
      have h : (p i.succ).len ≤ ∑ j : Fin s, (p j.succ).len :=
        single_le_sum (f := fun j : Fin s => (p j.succ).len) (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    have top : (a+1)*2^k ≤ 2^m := by
      have h := Nat.mul_le_mul_right (2^k) (show a+1 ≤ 2^L from (p 0).addr.isLt)
      rwa [←pow_add, show L+k=m by dsimp [k]; omega] at h
    have slice : (range (2^m)).filter (fun n => ∀ i, (p i).Contains (sequenceLift X m n i)) =
        (digitBlock a k).filter (fun n => ∀ i : Fin s, (p i.succ).Contains (X.trunc k n i)) := by
      ext n
      simp only [mem_filter, mem_range, digitBlock, mem_Ico]
      rw [Fin.forall_fin_succ]
      simp only [sequenceLift, Fin.cons_zero, Fin.cons_succ]
      rw [binaryFraction_mem _ hL]
      have eqv (i : Fin s) := trunc_mem_iff X (p i.succ) (lengths i) hk n i
      change (n < 2^m ∧ (a*2^k ≤ n ∧ n < (a+1)*2^k) ∧ _) ↔ _
      constructor
      · rintro ⟨_, hr, hs⟩
        exact ⟨hr, fun i => (eqv i).mp (hs i)⟩
      · rintro ⟨hr,hs⟩
        exact ⟨hr.2.trans_le top, hr, fun i => (eqv i).mpr (hs i)⟩
    rw [slice]
    rcases htk.eq_or_lt with h|h
    · have zero (i : Fin s) : (p i.succ).len = 0 := by
        have hle : (p i.succ).len ≤ ∑ j : Fin s, (p j.succ).len :=
          single_le_sum (f := fun j : Fin s => (p j.succ).len) (fun _ _ => Nat.zero_le _) (mem_univ i)
        omega
      rw [filter_true_of_mem, digitBlock_card, h]
      intro n _ i
      rw [BinaryExpansion.trunc, word_mem_iff _ (lengths i),
        show k - (p i.succ).len = k by rw [zero i, Nat.sub_zero],
        Nat.div_eq_of_lt (X.word k n i).isLt]
      have edge : 2^(p i.succ).len = 1 := by rw [zero i, pow_zero]
      have hh := (p i.succ).addr.isLt
      omega
    · have net := seq a k h
      have inj : Set.InjOn (X.trunc k) (digitBlock a k) := card_image_iff.mp (net.size.trans (digitBlock_card a k).symm)
      have hb := net.boxes (fun i => p i.succ) sum
      rwa [filter_image, card_image_of_injOn (inj.mono (filter_subset ..))] at hb

end
end ConvexHoles
