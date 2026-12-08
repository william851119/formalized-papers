import KKEntropy.FlatCountsPriority

namespace KKEntropy.Questions.FlatCounts.Jets
open Kakeya Module Finset
open scoped Classical
noncomputable section
variable {K P : Type*} [Field K] [DecidableEq P] [Fintype P] {k : ℕ}

/-- A time slice of the priority schedule, just before the point with label
j is considered at the common degree-minus-handicap score s. -/
def clock (ℓ : P→ℕ) (a : P→ℤ) (s : ℤ) (j : ℕ) (q : P) : ℕ :=
  (s+a q+if ℓ q<j then 1 else 0).toNat

private def cost (x : P→Fin k→K) (ℓ : P→ℕ) (a : P→ℤ) (n : ℕ) (s : ℤ) (p : P) :=
  if 0≤s+a p then increment x n (clock ℓ a s (ℓ p)) p else 0

omit [Fintype P] in
private theorem change_at (ℓ : P→ℕ) (a : P→ℤ) (s : ℤ) {p : P} (unique : Function.Injective ℓ) :
    clock ℓ a s (ℓ p+1) = if 0≤s+a p then advance (clock ℓ a s (ℓ p)) p else clock ℓ a s (ℓ p) := by
  funext q
  by_cases same : q=p
  · subst q
    by_cases h : 0≤s+a p <;> simp [clock,advance,h] <;> omega
  · have diff : ℓ q≠ℓ p := fun h => same (unique h)
    have eq : ℓ q<ℓ p+1 ↔ ℓ q<ℓ p := by omega
    by_cases h : 0≤s+a p <;> simp [clock,advance,h,same,eq]

private theorem clock_slice (x : P→Fin k→K) (ℓ : P→ℕ) (inj : Function.Injective ℓ)
    (a : P→ℤ) (n : ℕ) (s : ℤ) (j : ℕ) :
    (∑ p∈univ.filter (fun p => ℓ p<j),cost x ℓ a n s p) +
      finrank K (residual x (clock ℓ a s j) n) = finrank K (residual x (clock ℓ a s 0) n) := by
  letI : Module.Finite K (Space K k n) := Module.Finite.of_basis
    (MvPolynomial.basisRestrictSupport K (boundedExponents k n : Set (Exponent k)))
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases found : ∃ p,ℓ p=j
    · obtain ⟨p,rfl⟩ := found
      have split : univ.filter (fun y => ℓ y<ℓ p+1)=insert p (univ.filter (fun y => ℓ y<ℓ p)) := by
        ext q
        simp [le_iff_eq_or_lt,inj.eq_iff]
      rw [split,sum_insert (by simp),change_at ℓ a s inj]
      by_cases pos : 0≤s+a p
      · rw [cost,if_pos pos,if_pos pos]
        have le : finrank K (residual x (advance (clock ℓ a s (ℓ p)) p) n)≤
            finrank K (residual x (clock ℓ a s (ℓ p)) n) :=
          Submodule.finrank_mono (antitone x n (advance_ge _ _))
        unfold increment
        omega
      · rw [cost,if_neg pos,if_neg pos,zero_add]; exact ih
    · have absent : ∀ q,ℓ q≠j := fun q h => found ⟨q,h⟩
      have pred (q : P) : ℓ q<j+1 ↔ ℓ q<j := by have := absent q; omega
      have eq : clock ℓ a s (j+1)=clock ℓ a s j := by funext q; simp only [clock,pred]
      rw [eq]; simpa only [pred] using ih

private theorem full_slice (x : P→Fin k→K) (ℓ : P→ℕ) (inj : Function.Injective ℓ)
    (a : P→ℤ) (n : ℕ) (s : ℤ) : (∑ p,cost x ℓ a n s p)+finrank K (residual x (clock ℓ a (s+1) 0) n)
      =finrank K (residual x (clock ℓ a s 0) n) := by
  let m := univ.sup ℓ+1
  have bound (p : P) : ℓ p<m := by have := le_sup (f:=ℓ) (mem_univ p); dsimp [m]; omega
  have eq : clock ℓ a s m=clock ℓ a (s+1) 0 := by
    funext p; simp [clock,bound,add_assoc,add_comm,add_left_comm]
  have h := clock_slice x ℓ inj a n s m
  rw [eq,filter_true_of_mem (fun p _ => bound p)] at h
  exact h

private theorem clock_sum (x : P→Fin k→K) (ℓ : P→ℕ) (inj : Function.Injective ℓ)
    (a : P→ℤ) (n : ℕ) (lo : ℤ) (m : ℕ) :
    (∑ t∈range m,∑ p,cost x ℓ a n (lo+t) p)+finrank K (residual x (clock ℓ a (lo+m) 0) n)
      =finrank K (residual x (clock ℓ a lo 0) n) := by
  induction m with
  | zero => rw [Nat.cast_zero,add_zero,range_zero,sum_empty,zero_add]
  | succ m ih =>
    have step := full_slice x ℓ inj a n (lo+m)
    rw [sum_range_succ,Nat.cast_succ,←add_assoc,add_assoc (∑_∈_,_)]
    rw [step,ih]

omit [Fintype P] in
private theorem cost_range (x : P→Fin k→K) (ℓ : P→ℕ) (a : P→ℤ) (n : ℕ) (lo : ℤ) (m : ℕ)
    (p : P) (start : lo+a p≤0) (final : n<lo+m+a p) :
    (∑ t∈range m,cost x ℓ a n (lo+t) p)=assigned x ℓ a n p := by
  let begin := (-(lo+a p)).toNat
  have val : (begin:ℤ)= -(lo+a p) := Int.toNat_of_nonneg (by omega)
  let f (r : ℕ) := increment x n (before ℓ a p r) p
  have live (t : ℕ) (h : begin≤t) :
      cost x ℓ a n (lo+t) p=f (t-begin) := by
    have pos : 0≤lo+t+a p := by omega
    have eq : clock ℓ a (lo+t) (ℓ p)=before ℓ a p (t-begin) := by
      funext q; unfold clock before; have cast := Nat.cast_sub (R:=ℤ) h
      omega
    simp only [cost,if_pos pos,eq,f]
  have early (t : ℕ) (h : t<begin) : cost x ℓ a n (lo+t) p=0 := by
    simp only [cost,if_neg (by omega : ¬0≤lo+t+a p)]
  have late (r : ℕ) (l : n<r) : f r=0 := by
    have big : n<before ℓ a p r p := by rwa [before_self]
    unfold f increment
    rw [exhausted x _ big,finrank_bot,Nat.zero_sub]
  have len : m=begin+(n+1)+(m-(begin+(n+1))) := by omega
  rw [len,sum_range_add,sum_range_add,assigned]
  have init : (∑ t∈range begin,cost x ℓ a n (lo+t) p)=0 := sum_eq_zero fun t h => early t (mem_range.mp h)
  have middle : (∑ t∈range (n+1),cost x ℓ a n (lo+↑(begin+t)) p)=∑ t∈range (n+1),f t := by
    apply sum_congr rfl; intro t _
    rw [live _ (by omega),Nat.add_sub_cancel_left]
  have endZero : (∑ t∈range (m-(begin+(n+1))),cost x ℓ a n (lo+↑(begin+(n+1)+t)) p)=0 := by
    apply sum_eq_zero; intro t _
    rw [live _ (by omega),late _ (by omega)]
  rw [init,middle,endZero,zero_add,add_zero]

/-- On each nonempty flat the selected increments exhaust exactly the full
dimension of its polynomial space, for every integer handicap. -/
theorem assigned_total [Nonempty P] (x : P→Fin k→K) (ℓ : P→ℕ) (inj : Function.Injective ℓ)
    (a : P→ℤ) (n : ℕ) : (∑p,assigned x ℓ a n p)=(n+k).choose k := by
  let bound := univ.sup (fun p => (a p).natAbs)
  have ab (p : P) : (a p).natAbs≤bound := le_sup (f:=fun p => (a p).natAbs) (mem_univ p)
  let lo : ℤ := -(bound:ℤ)
  let m := 2*bound+n+1
  have start (p : P) : lo+a p≤0 := by have := ab p; dsimp [lo]; omega
  have final (p : P) : n<lo+m+a p := by have := ab p; dsimp [lo,m]; omega
  have first : clock ℓ a lo 0=0 := by funext p; simpa [clock] using start p
  have big (p : P) : n<clock ℓ a (lo+m) 0 p := by have := final p; simp [clock]; omega
  have count := clock_sum x ℓ inj a n lo m
  rw [sum_comm,first,noConditions,finrank_top,dimension,exhausted x _ (big (Classical.arbitrary P)),finrank_bot,add_zero] at count
  rw [←count]
  exact sum_congr rfl (fun p _ => (cost_range x ℓ a n lo m p (start p) (final p)).symm)

end
end KKEntropy.Questions.FlatCounts.Jets
