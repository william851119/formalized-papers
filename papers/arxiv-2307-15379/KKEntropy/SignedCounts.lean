import KKEntropy.Fibers
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace KKEntropy.Forbidding
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] {d : ℕ} {c : ℕ→ℕ}
variable (F : Forbidding V d c)

/-- Even when a later cᵢ exceeds |S|, the signed product is correct. The first
stage with no good extensions gives a zero factor before recursion stops. -/
private theorem cast_factors {S : Finset V} (hs : F.Compatible S) {A : Multiset V} {k : ℕ}
    (hg : F.good A) (hin : ∀ x∈A,x∈S) (hd : A.card+k≤d) :
    ((∏ i∈range k,(S.card - c (A.card+i)) : ℕ):ℝ) =
      ∏ i∈range k,((S.card:ℝ) - c (A.card+i)) := by
  classical
  induction k generalizing A with
  | zero => simp
  | succ k ih =>
    have ha : A.card<d := by omega
    have sub := hs A ha hg hin
    have hb := F.card_bad ha hg
    have size : c A.card≤S.card := hb ▸ card_le_card sub
    rw [prod_range_succ',prod_range_succ',Nat.cast_mul,Nat.add_zero,Nat.cast_sub size]
    by_cases equal : S.card=c A.card
    · simp [equal]
    · have nonempty : (S \ F.bad A).Nonempty := by
        apply card_pos.mp
        rw [card_sdiff_of_subset sub,hb]
        omega
      obtain ⟨x,hx⟩ := nonempty
      obtain ⟨xin,xgood⟩ := mem_sdiff.mp hx
      have g : F.good (x ::ₘ A) := Classical.not_not.mp (fun hn => xgood ((F.mem_bad ha hg).mpr hn))
      have inc (y : V) (hy : y∈x ::ₘ A) : y∈S := (Multiset.mem_cons.mp hy).elim (fun e => e ▸ xin) (hin y)
      have tail := ih g inc (by simp; omega)
      apply congrArg (fun s : ℝ => s*((S.card:ℝ)-c A.card))
      simpa [Nat.add_comm,Nat.add_left_comm] using tail

/-- Proposition 4.3, with the paper's signed real factors. -/
theorem card_completions_real {S : Finset V} (hs : F.Compatible S) {A : Multiset V} {k : ℕ}
    (hg : F.good A) (hin : ∀ x∈A,x∈S) (hd : A.card+k≤d) :
    ((F.completions S A k).card:ℝ) = ∏ i∈range k,((S.card:ℝ) - c (A.card+i)) := by
  rw [F.card_completions hs hg hin hd]
  exact F.cast_factors hs hg hin hd

theorem card_tuples_real {S : Finset V} (hs : F.Compatible S) {k : ℕ} (hd : k≤d) :
    ((F.tuples S k).card:ℝ) = ∏ i∈range k,((S.card:ℝ)-c i) := by
  simpa [tuples] using F.card_completions_real hs F.zero_good (by simp) (by simpa using hd : (0:Multiset V).card+k≤d)

theorem card_prefix_real {S : Finset V} (hs : F.Compatible S) {k : ℕ} (h : k≤d)
    (u : Fin k→V) (hu : u∈F.tuples S k) :
    (((F.tuples S d).filter fun w => initial h w=u).card:ℝ) =
      ∏ i∈range (d-k),((S.card:ℝ)-c (k+i)) := by
  classical
  rw [F.card_prefix hs h u,if_pos hu]
  obtain ⟨hin,hg⟩ := F.mem_tuples.mp hu
  simpa using F.cast_factors (k := d-k) hs hg
    (fun x hx => by obtain ⟨i,rfl⟩ := mem_bag.mp hx; exact hin i) (by simp; omega)

end KKEntropy.Forbidding
