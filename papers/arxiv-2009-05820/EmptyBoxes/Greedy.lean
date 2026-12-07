import EmptyBoxes.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace EmptyBoxes
open Finset

/-- Index with maximum integer score in the inclusive interval [0,m]. -/
def bestIndex (f : ℕ→ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => let prev := bestIndex f m
           if f prev < f (m+1) then m+1 else prev

theorem bestIndex_spec (f : ℕ→ℕ) (m : ℕ) :
    bestIndex f m≤m ∧ ∀ i≤m, f i≤f (bestIndex f m) := by
  induction m with
  | zero => simp [bestIndex]
  | succ m ih =>
    simp only [bestIndex]
    split_ifs with h
    · refine ⟨le_rfl,fun i hi => ?_⟩
      rcases Nat.eq_or_lt_of_le hi with rfl|lt
      · exact le_rfl
      · exact (ih.2 i (by omega)).trans h.le
    · refine ⟨by omega,fun i hi => ?_⟩
      rcases Nat.eq_or_lt_of_le hi with rfl|lt
      · omega
      · exact ih.2 i (by omega)

section
variable {τ : Type*} [DecidableEq τ] (H : τ → Finset ℕ) (M : ℕ)

def hitScore (R : Finset τ) (x : ℕ) := (R.filter (fun t => x∈H t)).card

/-- Conditional expectations: maximize the number of currently unhit targets
hit by the next left endpoint. The state records the selected starts and the
targets they have yet to hit. -/
def greedy (targets : Finset τ) : ℕ → Finset ℕ × Finset τ
  | 0 => (∅,targets)
  | t+1 =>
    let z := greedy targets t
    if z.2=∅ then z else
      let x := bestIndex (hitScore H z.2) (M-1)
      (insert x z.1,z.2.filter (fun a => x∉H a))

theorem greedy_spec (targets : Finset τ) (hM : 0<M) (t : ℕ) :
    let S := greedy H M targets t
    S.1.card≤t ∧ (∀ x∈S.1, x<M) ∧
    (∀ a, a∈S.2 ↔ a∈targets ∧ ∀ x∈S.1, x∉H a) := by
  induction t with
  | zero => simp [greedy]
  | succ t ih =>
    dsimp only at ih ⊢
    rw [greedy]
    split_ifs with e
    · exact ⟨ih.1.trans (by omega),ih.2⟩
    · let x := bestIndex (hitScore H (greedy H M targets t).2) (M-1)
      have hx : x<M := (bestIndex_spec _ _).1.trans_lt (by omega)
      exact ⟨(card_insert_le _ _).trans (Nat.add_le_add_right ih.1 1),by
        simpa only [forall_mem_insert] using And.intro hx ih.2.1,fun a => by
        simp only [mem_filter,ih.2.2,forall_mem_insert]
        tauto⟩

theorem greedy_stable {targets : Finset τ} {a b : ℕ} (h : a≤b)
    (empty : (greedy H M targets a).2=∅) : greedy H M targets b=greedy H M targets a := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction j with
  | zero => rfl
  | succ j ih => simp only [←Nat.add_assoc] at *; rw [greedy,ih,if_pos empty]

omit [DecidableEq τ] in
theorem score_bound (R : Finset τ) {q : ℕ} (hM : 0<M)
    (valid : ∀ t∈R, H t ⊆ range M ∧ M ≤ q*(H t).card) :
    R.card ≤ q*hitScore H R (bestIndex (hitScore H R) (M-1)) := by
  let f := hitScore H R
  have hit (t : τ) (ht : t∈R) : ∑ x∈range M,(if x∈H t then 1 else 0 : ℕ) = (H t).card := by
    have eq : (range M).filter (fun x => x∈H t)=H t := by
      ext x
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun hx => (valid t ht).1 hx)
    simp only [sum_boole,eq,Nat.cast_id]
  have score (x : ℕ) : f x = ∑ t∈R,(if x∈H t then 1 else 0 : ℕ) := by simp [f,hitScore]
  have av : M*R.card≤ q* (∑ x∈range M,f x) := by
    calc _ = ∑ _t∈R,M := by simp [mul_comm]
         _ ≤ ∑ t∈R,q*(H t).card := sum_le_sum (fun t ht => (valid t ht).2)
         _ = q*(∑ t∈R,∑ x∈range M,(if x∈H t then 1 else 0 : ℕ)) := by
           rw [mul_sum]; exact sum_congr rfl (fun t ht => by rw [hit t ht])
         _ = _ := by rw [sum_comm]; simp_rw [score]
  have upper : ∑ x∈range M,f x ≤ M*f (bestIndex f (M-1)) := by
    calc _ ≤ ∑ _x∈range M,f (bestIndex f (M-1)) := sum_le_sum (fun x hx => (bestIndex_spec _ _).2 x (by have := mem_range.mp hx; omega))
         _ = _ := by simp
  apply Nat.le_of_mul_le_mul_left (c:=M) _ hM
  exact av.trans ((Nat.mul_le_mul_left _ upper).trans_eq (by ring))

theorem greedy_decay {targets : Finset τ} {q : ℕ} (hM : 0<M) (hq : 1≤q)
    (valid : ∀ t∈targets, H t ⊆ range M ∧ M ≤ q*(H t).card) (k : ℕ) :
    ((greedy H M targets k).2.card:ℝ) ≤ (1-1/(q:ℝ))^k * targets.card := by
  have qr : (0:ℝ)<q := by exact_mod_cast hq
  have factor : 0≤1-1/(q:ℝ) := by rw [sub_nonneg,div_le_one qr]; exact_mod_cast hq
  induction k with
  | zero => simp [greedy]
  | succ k ih =>
    let z := greedy H M targets k
    have next : ((greedy H M targets (k+1)).2.card:ℝ) ≤ (1-1/(q:ℝ))*z.2.card := by
      rw [greedy]
      change ((if z.2=∅ then z else _).2.card:ℝ) ≤ _
      split_ifs with empty
      · simp [empty]
      · let x := bestIndex (hitScore H z.2) (M-1)
        have sub (t : τ) (ht : t∈z.2) := ((greedy_spec H M targets hM k).2.2 t).mp ht |>.1
        have cov := score_bound H M z.2 hM (fun t ht => valid t (sub t ht))
        have part := card_filter_add_card_filter_not (s:=z.2) (fun a => x∈H a)
        change hitScore H z.2 x+(z.2.filter (fun a => x∉H a)).card=z.2.card at part
        have score' : (z.2.card:ℝ)≤(q:ℝ)*hitScore H z.2 x := by exact_mod_cast cov
        have part' : (hitScore H z.2 x:ℝ)+((z.2.filter (fun a => x∉H a)).card:ℝ)=z.2.card := by exact_mod_cast part
        change ((z.2.filter (fun a => x∉H a)).card:ℝ) ≤ _
        have h := (div_le_iff₀ qr).mpr (by linarith : (z.2.card:ℝ)≤(hitScore H z.2 x:ℝ)*q)
        linarith [show (1/(q:ℝ))*(z.2.card:ℝ)=z.2.card/(q:ℝ) by ring]
    calc _ ≤ _ := next
         _ ≤ (1-1/(q:ℝ))*((1-1/(q:ℝ))^k*targets.card) := mul_le_mul_of_nonneg_left ih factor
         _ = _ := by ring

end
end EmptyBoxes
