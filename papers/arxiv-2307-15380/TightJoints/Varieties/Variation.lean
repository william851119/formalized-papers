import TightJoints.Varieties.Incidences
import KKEntropy.FlatCountsBalance

namespace TightJoints.Varieties
open Curves Module Finset Function
open KKEntropy.Questions.FlatCounts.Balance (lower)
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] {d : ℕ}

private theorem local_shift [DecidableEq P] {V : Variety K d} (X : Sites V P) (tag : P→ℕ)
    (a : P→ℤ) (n : ℕ) (S : Finset P) {p : P} (outside : p∉S) :
    X.assigned tag (lower a S 1) (n+1) p ≤ X.assigned tag a (n+1) p+
      S.card*(V.dimension (n+1)-V.dimension n) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show lower a ∅ 1=a by funext q; simp [lower]]
    simp
  | @insert q S hq ih =>
    obtain ⟨neq,notin⟩ := (show p≠q ∧ p∉S by simpa only [mem_insert,not_or] using outside)
    let b := lower a (insert q S) 1
    have old : Function.update b q (b q+1)=lower a S 1 := by
      funext j; by_cases eq : j=q
      · subst j; simp [b,lower,hq]
      · simp [b,lower,eq]
    have one := (X.assigned_unit tag b n neq).2
    rw [old] at one
    rw [card_insert_of_notMem hq,add_mul,one_mul]
    change X.assigned tag b (n+1) p≤_
    have prev := ih notin
    omega

namespace Incidences
variable {V : L→Variety K d} (C : Incidences V P)

omit [Fintype P] in
theorem count_high (tag : P→ℕ) (a : P→ℤ) (n : ℕ) (S : Finset P) {p : P}
    (yes : p∈S) (l : L) : C.count tag (lower a S 1) n p l ≤ C.count tag a n p l := by
  by_cases mem : p∈C.sites l
  · rw [C.count_at _ _ _ _ _ mem,C.count_at _ _ _ _ _ mem]
    apply Sites.assigned_mono
    intro q
    change lower a S 1 p-lower a S 1 q.val≤a p-a q.val
    by_cases h : q.val∈S <;> simp [lower,yes,h]
  · simp [count,mem]

omit [Fintype P] in
theorem count_low (tag : P→ℕ) (a : P→ℤ) (n : ℕ) (S : Finset P) {p : P}
    (no : p∉S) (l : L) : C.count tag a n p l ≤ C.count tag (lower a S 1) n p l := by
  by_cases mem : p∈C.sites l
  · rw [C.count_at _ _ _ _ _ mem,C.count_at _ _ _ _ _ mem]
    apply Sites.assigned_mono
    intro q
    change a p-a q.val≤lower a S 1 p-lower a S 1 q.val
    by_cases h : q.val∈S <;> simp [lower,no,h]; omega
  · simp [count,mem]

theorem count_shift (tag : P→ℕ) (a : P→ℤ) (n : ℕ) (S : Finset P) {p : P}
    (no : p∉S) (l : L) :
    C.count tag (lower a S 1) (n+1) p l ≤ C.count tag a (n+1) p l+
      Fintype.card P*((V l).dimension (n+1)-(V l).dimension n) := by
  by_cases mem : p∈C.sites l
  · let s := univ.filter fun q : C.sites l => q.val∈S
    let here : C.sites l := ⟨p,mem⟩
    have out : here∉s := by simpa [s,here] using no
    let b (q : C.sites l) := a q.val
    have same : lower b s 1=fun q => lower a S 1 q.val := by funext q; simp [lower,b,s]
    have bound := local_shift (C.localSites l) (fun q => tag q.val) b n s out
    have lhs : (C.localSites l).assigned (fun q => tag q.val) (lower b s 1) (n+1) here =
        (C.localSites l).assigned (fun q => tag q.val) (fun q => lower a S 1 q.val) (n+1) here :=
      congrArg (fun h => (C.localSites l).assigned (fun q => tag q.val) h (n+1) here) same
    have size : s.card≤Fintype.card P := (card_le_univ _).trans (Fintype.card_le_of_injective _ Subtype.val_injective)
    rw [C.count_at _ _ _ _ _ mem,C.count_at _ _ _ _ _ mem]
    exact lhs.ge.trans (bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ size) _))
  · simp [count,mem]

theorem count_conservation (tag : P→ℕ) (inj : Injective tag) (a b : P→ℤ) (n : ℕ) (l : L) :
    (∑p,C.count tag a n p l)=∑p,C.count tag b n p l := by
  by_cases nonempty : (C.sites l).Nonempty
  · letI : Nonempty (C.sites l) := nonempty.to_subtype
    have same (u : P→ℤ) : (∑ p,C.count tag u n p l)=(V l).dimension n := by
      let g (p : P) := C.count tag u n p l
      change ∑ p,g p=_
      rw [show ∑p,g p=∑p∈C.sites l,g p from (sum_subset (subset_univ _) (fun p _ out => by simp [g,count,out])).symm,
        ←(C.sites l).sum_coe_sort g]
      simp only [g,fun q : C.sites l => C.count_at tag u n q.val l q.prop]
      exact (C.localSites l).assigned_total _ (inj.comp Subtype.val_injective) _ _
    rw [same,same]
  · have no (p : P) : p∉C.sites l := fun h => nonempty ⟨p,h⟩
    simp [count,no]

omit [Fintype P] in
theorem count_exhaust (tag : P→ℕ) (a : P→ℤ) (n : ℕ) (S : Finset P) {p q : P}
    (yes : p∈S) (no : q∉S) (l : L) (hp : p∈C.sites l) (hq : q∈C.sites l) :
    ∃t,C.count tag (lower a S t) n p l=0 := by
  let N := (C.localSites l).cutoff n
  let t := (a p-a q+(N:ℤ)).toNat+1
  refine ⟨t,?_⟩
  rw [C.count_at _ _ _ _ _ hp]
  apply Sites.assigned_bounded (q := ⟨q,hq⟩)
  change lower a S t p<lower a S t q-(N:ℤ)
  simp [lower,yes,no,t]; omega

end Incidences
end
end TightJoints.Varieties
