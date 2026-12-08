import KKEntropy.Conditioning
import CliquePowers.EntropyConditionalLaw

namespace KKEntropy
open CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {Ω J : Type*} [Fintype Ω] [Fintype J] {n : ℕ} {V : Fin n→Type*} [∀ i, Fintype (V i)]

private def revealed (X : Ω→∀ i, V i) (S : Finset (Fin n)) (k : ℕ) (a : Ω) (i : Fin n) :
    Option (V i) := if i.val<k ∧ i∈S then some (X a i) else none

omit [Fintype Ω] [∀ i, Fintype (V i)] in
private theorem revealed_eq (X : Ω→∀ i, V i) (S : Finset (Fin n)) (k : ℕ) (a b : Ω) :
    revealed X S k a = revealed X S k b ↔ ∀ i : Fin n, i.val<k → i∈S → X a i=X b i := by
  constructor
  · intro h i hk hs
    simpa [revealed,hk,hs] using congrFun h i
  · intro h
    funext i
    by_cases hi : i.val<k ∧ i∈S
    · simp [revealed,hi,h i hi.1 hi.2]
    · simp [revealed,hi]

/-- The entropy of a coordinate restriction. -/
def restrictedH (P : Law Ω) (X : Ω→∀ i, V i) (S : Finset (Fin n)) :=
  nats (push P (fun a (i : S) => X a i))

private theorem projected (P : Law Ω) (X : Ω→∀ i, V i) (S : Finset (Fin n)) :
    nats (push P (revealed X S n))=restrictedH P X S := by
  apply nats_fibers
  intro a b
  rw [revealed_eq]
  exact ⟨fun h => funext fun i => h i i.val.isLt i.property,
    fun h i _ hi => congrFun h ⟨i,hi⟩⟩

private theorem entropy_zero (P : Law Ω) (X : Ω→∀ i, V i) (S : Finset (Fin n)) :
    nats (push P (revealed X S 0))=0 := by
  have mass (a : Ω) : (push P (revealed X S 0)).mass (revealed X S 0 a)=1 := by
    rw [push_mass]
    simpa only [revealed_eq,Nat.not_lt_zero,false_implies,implies_true,ite_true] using P.total
  rw [nats_push]
  simp only [mass,log_one,mul_zero,sum_const_zero,neg_zero]

private theorem entropy_step (P : Law Ω) (X : Ω→∀ i, V i) (S : Finset (Fin n)) (i : Fin n) :
    nats (push P (revealed X S (i.val+1)))-nats (push P (revealed X S i.val)) =
      if i∈S then given P (fun a => X a i) (revealed X S i.val) else 0 := by
  by_cases hi : i∈S
  · rw [if_pos hi,given]
    congr 1
    apply nats_fibers
    intro a b
    simp only [Prod.mk.injEq,revealed_eq]
    constructor
    · exact fun h => ⟨fun j hj => h j (by omega),h i (by omega) hi⟩
    · rintro ⟨h,eq⟩ j hj hs
      by_cases he : j=i
      · subst j; exact eq
      · exact h j (by have := Fin.val_ne_of_ne he; omega) hs
  · rw [if_neg hi,sub_eq_zero]
    apply nats_fibers
    intro a b
    simp only [revealed_eq]
    constructor
    · exact fun h j hj => h j (by omega)
    · intro h j hj hs
      have ne : j≠i := fun e => hi (e ▸ hs)
      exact h j (by have := Fin.val_ne_of_ne ne; omega) hs

private theorem telescope (g : ℕ→ℝ) (z : g 0=0) (n : ℕ) :
    (∑ i ∈ range n, (g (i+1)-g i))=g n := by
  induction n with
  | zero => simp [z]
  | succ n ih => rw [sum_range_succ,ih]; ring

private theorem restricted_chain (P : Law Ω) (X : Ω→∀ i, V i) (S : Finset (Fin n)) :
    restrictedH P X S=∑ i, if i∈S then given P (fun a => X a i) (revealed X S i.val) else 0 := by
  rw [←projected]
  simp_rw [←entropy_step]
  rw [Fin.sum_univ_eq_sum_range (fun k => nats (push P (revealed X S (k+1)))-nats (push P (revealed X S k))) n]
  exact (telescope (fun k => nats (push P (revealed X S k))) (entropy_zero P X S) n).symm

/-- Theorem 2.4 (Shearer's inequality) with repeated sets, heterogeneous
finite alphabets and coordinates covered at least k times. -/
theorem theorem2_4 (P : Law Ω) (X : Ω→∀ i, V i) (S : J→Finset (Fin n)) (k : ℕ)
    (cover : ∀ i, k≤(univ.filter (fun j => i∈S j)).card) :
    (k:ℝ)*nats (push P X) ≤ ∑ j, restrictedH P X (S j) := by
  let g (i : Fin n) := given P (fun a => X a i) (revealed X univ i.val)
  have full : restrictedH P X univ=nats (push P X) := by
    apply nats_fibers
    intro a b
    exact ⟨fun h => funext fun i => congrFun h ⟨i,mem_univ _⟩,
      fun h => funext fun i => congrFun h i.val⟩
  have total : nats (push P X)=∑ i, g i := by
    rw [←full,restricted_chain]
    simp [g]
  rw [total,mul_sum]
  simp_rw [restricted_chain]
  rw [sum_comm (s:=@univ J _) (t:=@univ (Fin n) _)]
  apply sum_le_sum
  intro i _
  calc
    _ ≤ ((univ.filter (fun j => i∈S j)).card:ℝ)*g i :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cover i)) (given_nonneg ..)
    _ = ∑ j, if i∈S j then g i else 0 := by rw [←sum_filter,sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      split
      · apply given_finer
        intro a b eq
        exact (revealed_eq ..).mpr fun l hl _ => (revealed_eq ..).mp eq l hl (mem_univ l)
      · exact le_rfl

/-- Theorem 2.5, using the n possible omissions as the covering family. -/
theorem theorem2_5 (P : Law Ω) (X : Ω→∀ i, V i) :
    ((n-1:ℕ):ℝ)*nats (push P X) ≤ ∑ i : Fin n, restrictedH P X (univ.erase i) := by
  apply theorem2_4
  intro i
  have eq : univ.filter (fun j : Fin n => i∈univ.erase j)=univ.erase i := by
    ext j
    simp [ne_comm]
  change n-1 ≤ (univ.filter (fun j : Fin n => i∈univ.erase j)).card
  rw [eq,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

end
end KKEntropy
