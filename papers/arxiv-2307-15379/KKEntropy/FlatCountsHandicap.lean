import KKEntropy.FlatCountsSites

namespace KKEntropy.Questions.FlatCounts
open Finset Function
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [DecidableEq P] {k : ℕ}

omit [Fintype P] in
private theorem local_shift (x : P→Fin k→K) (injX : Injective x) (ℓ : P→ℕ)
    (a : P→ℤ) (n : ℕ) (S : Finset P) {p : P} (outside : p∉S) :
    Jets.assigned x ℓ (Balance.lower a S 1) (n+1) p≤Jets.assigned x ℓ a (n+1) p+
      S.card*((n+1+k).choose k-(n+k).choose k) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show Balance.lower a ∅ 1=a by funext q; simp [Balance.lower]]
    simp
  | @insert q S hq ih =>
    obtain ⟨neq,notin⟩ := (show p≠q ∧ p∉S by simpa only [mem_insert,not_or] using outside)
    let b := Balance.lower a (insert q S) 1
    have old : Function.update b q (b q+1)=Balance.lower a S 1 := by
      funext j; by_cases eq : j=q
      · subst j; simp [b,Balance.lower,hq]
      · simp [b,Balance.lower,eq]
    have one := (Jets.assigned_unit x injX ℓ b n neq).2
    rw [old] at one
    rw [card_insert_of_notMem hq,add_mul,one_mul]
    change Jets.assigned x ℓ b (n+1) p≤_
    have prev := ih notin
    omega

variable (pick : P→Fin 3→L) (dim : L→ℕ) (x : ∀ l,sites pick l→Fin (dim l)→K)
    (tag : P→ℕ)

private theorem high (a : P→ℤ) (S : Finset P) {p : P} (yes : p∈S) (n : ℕ) (i : Fin 3) :
    counts pick dim x tag n (Balance.lower a S 1) p i≤counts pick dim x tag n a p i := by
  apply Jets.assigned_mono
  intro q
  change Balance.lower a S 1 p-Balance.lower a S 1 q.val≤a p-a q.val
  by_cases h : q.val∈S <;> simp [Balance.lower,yes,h]

private theorem low (a : P→ℤ) (S : Finset P) {p : P} (no : p∉S) (n : ℕ) (i : Fin 3) :
    counts pick dim x tag n a p i≤counts pick dim x tag n (Balance.lower a S 1) p i := by
  apply Jets.assigned_mono
  intro q
  change a p-a q.val≤Balance.lower a S 1 p-Balance.lower a S 1 q.val
  by_cases h : q.val∈S <;> simp [Balance.lower,no,h]; omega

/-- One global lowering operation changes an outside joint's count on its
chosen flat by at most one boundary layer per changed incident point. -/
theorem count_shift (injective : ∀l,Injective (x l)) (a : P→ℤ) (S : Finset P) {p : P}
    (no : p∉S) (n : ℕ) (i : Fin 3) :
    let k := dim (pick p i)
    counts pick dim x tag (n+1) (Balance.lower a S 1) p i ≤ counts pick dim x tag (n+1) a p i+
      Fintype.card P*((n+1+k).choose k-(n+k).choose k) := by
  let l := pick p i
  let s := Finset.univ.filter (fun q : sites pick l => q.val∈S)
  have notin : site pick p i∉s := by simpa [s,site] using no
  let b (q : sites pick l) := a q.val
  have same : Balance.lower b s 1=fun q => Balance.lower a S 1 q.val := by
    funext q; simp [Balance.lower,b,s]
  have bound := local_shift (x l) (injective l) (fun q => tag q.val) b n s notin
  rw [same] at bound
  have size : s.card≤Fintype.card P := (card_le_univ _).trans (Fintype.card_le_of_injective _ (Subtype.val_injective (p:=fun q => q∈sites pick l)))
  exact bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ size) _)

def capacity (n k : ℕ) := (n+1+k).choose k
def gain (n k : ℕ) := capacity n k-(n+k).choose k

def variation (D : Fin 3→ℕ) (J n : ℕ) := J*(
    gain n (D 0)*capacity n (D 1)*capacity n (D 2)+
    capacity n (D 0)*gain n (D 1)*capacity n (D 2)+
    capacity n (D 0)*capacity n (D 1)*gain n (D 2))

private theorem product_change (u v cap delta : Fin 3→ℕ)
    (increase : ∀i,u i≤v i) (bound : ∀i,v i≤cap i) (step : ∀i,v i≤u i+delta i) :
    (∏i,v i)≤(∏i,u i)+delta 0*cap 1*cap 2+cap 0*delta 1*cap 2+cap 0*cap 1*delta 2 := by
  have h₀ := Nat.mul_le_mul (Nat.mul_le_mul (show v 0-u 0≤delta 0 by have := step 0; omega) (bound 1)) (bound 2)
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul ((increase 0).trans (bound 0)) (show v 1-u 1≤delta 1 by have := step 1; omega)) (bound 2)
  have h₂ := Nat.mul_le_mul (Nat.mul_le_mul ((increase 0).trans (bound 0)) ((increase 1).trans (bound 1))) (show v 2-u 2≤delta 2 by have := step 2; omega)
  have expand : v 0*v 1*v 2 = u 0*u 1*u 2+(v 0-u 0)*v 1*v 2+u 0*(v 1-u 1)*v 2+u 0*u 1*(v 2-u 2) := by
    have eq (i) := Nat.sub_add_cancel (increase i)
    have a : (v 0-u 0)*v 1*v 2+u 0*v 1*v 2=v 0*v 1*v 2 := by rw [←add_mul,←add_mul,eq]
    have b : u 0*(v 1-u 1)*v 2+u 0*u 1*v 2=u 0*v 1*v 2 := by rw [←add_mul,←mul_add,eq]
    have c : u 0*u 1*(v 2-u 2)+u 0*u 1*u 2=u 0*u 1*v 2 := by rw [←mul_add,eq]
    omega
  rw [Fin.prod_univ_three,Fin.prod_univ_three,expand]
  omega

theorem balanced_counts [Fintype L] (distinct : ∀p,Injective (pick p)) (connect : Connected pick)
    (injective : ∀l,Injective (x l)) (label : Injective tag) (D : Fin 3→ℕ)
    (dims : ∀p i,dim (pick p i)=D i) (n : ℕ) :
    ∃ a : P→ℤ, ∀ p q, Balance.mass (counts pick dim x tag (n+1)) a q≤
      Balance.mass (counts pick dim x tag (n+1)) a p+Fintype.card P*variation D (Fintype.card P) n := by
  let c := counts pick dim x tag (n+1)
  let J := Fintype.card P
  apply Balance.exists_handicap c (variation D J n)
  · intro a S p h i; exact high pick dim x tag a S h _ i
  · intro a S p h i; exact low pick dim x tag a S h _ i
  · intro a S p h
    let b := Balance.lower a S 1
    have grow (i) : c a p i≤c b p i := low pick dim x tag a S h _ i
    have bound (i) : c b p i≤capacity n (D i) := by
      simpa only [dims,capacity] using count_le pick dim x tag label (n+1) b p i
    have steps (i) : c b p i≤c a p i+J*gain n (D i) := by
      simpa only [dims,gain,capacity] using count_shift pick dim x tag injective a S h n i
    have chg := product_change (c a p) (c b p) _ _ grow bound steps
    unfold Balance.mass variation
    change (∏i,c b p i)≤_
    convert chg using 1; ring
  · intro a S
    exact (counts_capacity pick distinct dim x tag label _ _).trans (counts_capacity pick distinct dim x tag label _ _).symm
  · intro a S ne proper
    obtain ⟨p,hp,q,hq,i,j,e⟩ := connect S ne proper
    let t := (a p-a q+(n+2:ℕ)).toNat+1
    have far : Balance.lower a S t p < Balance.lower a S t q-(n+1:ℕ) := by
      simp [Balance.lower,hp,hq,t]; omega
    let q' : sites pick (pick p i) := ⟨q,mem_filter.mpr ⟨mem_univ _,j,e.symm⟩⟩
    refine ⟨t,p,hp,prod_eq_zero (mem_univ i) ?_⟩
    exact Jets.assigned_bounded (x (pick p i)) (fun y => tag y.val) (fun y => Balance.lower a S t y.val) (n+1) (p:=site pick p i) (q:=q') far

end
end KKEntropy.Questions.FlatCounts
