import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Finset.Card


namespace KKEntropy

open Finset
open scoped BigOperators

/-- Definition 4.1. The harmless grade zero makes the first extension follow the same rule. -/
structure Forbidding (V : Type*) [DecidableEq V] (d : ℕ) (c : ℕ → ℕ) where
  good : Multiset V → Prop
  bad : Multiset V → Finset V
  zero_good : good 0
  c_zero : c 0 = 0
  c_mono : ∀ {i j}, i ≤ j → j < d → c i ≤ c j
  hereditary : ∀ {A : Multiset V} {x}, A.card < d → good (x ::ₘ A) → good A
  mem_bad : ∀ {A : Multiset V} {x}, A.card < d → good A → (x ∈ bad A ↔ ¬ good (x ::ₘ A))
  card_bad : ∀ {A : Multiset V}, A.card < d → good A → (bad A).card = c A.card

variable {V : Type*} {d : ℕ} {c : ℕ → ℕ}

/-- The elements of an ordered tuple, with multiplicities. -/
def bag {k : ℕ} (w : Fin k → V) : Multiset V := (List.ofFn w : Multiset V)

@[simp] theorem card_bag {k : ℕ} (w : Fin k → V) : (bag w).card = k := by simp [bag]

@[simp] theorem mem_bag {k : ℕ} {w : Fin k → V} {x : V} :
    x ∈ bag w ↔ ∃ i, w i = x := by simp [bag]

@[simp] theorem bag_zero (w : Fin 0 → V) : bag w = 0 := by simp [bag]

theorem bag_cons {k : ℕ} (x : V) (w : Fin k → V) :
    bag (Fin.cons x w) = x ::ₘ bag w := by simp [bag, List.ofFn_succ]

theorem bag_perm {k : ℕ} (w : Fin k → V) (σ : Equiv.Perm (Fin k)) :
    bag (w ∘ σ) = bag w := Quot.sound (σ.ofFn_comp_perm w)

namespace Forbidding

variable [DecidableEq V] (F : Forbidding V d c)

/-- A compatible set contains every forbidden extension of its good partial multisets. -/
def Compatible (S : Finset V) : Prop :=
  ∀ A : Multiset V, A.card < d → F.good A → (∀ x ∈ A, x ∈ S) → F.bad A ⊆ S

/-- Ordered completions of a prescribed starting multiset. -/
noncomputable def completions (S : Finset V) (A : Multiset V) (k : ℕ) : Finset (Fin k → V) := by
  classical
  exact (Fintype.piFinset fun _ : Fin k => S).filter (fun w => F.good (A + bag w))

@[simp] theorem mem_completions {S : Finset V} {A : Multiset V} {k : ℕ} {w : Fin k → V} :
    w ∈ F.completions S A k ↔ (∀ i, w i ∈ S) ∧ F.good (A + bag w) := by
  classical
  simp [completions, Fintype.mem_piFinset]

/-- The paper's family of good ordered tuples on a compatible set. -/
noncomputable def tuples (S : Finset V) (k : ℕ) := F.completions S 0 k

@[simp] theorem mem_tuples {S : Finset V} {k : ℕ} {w : Fin k → V} :
    w ∈ F.tuples S k ↔ (∀ i, w i ∈ S) ∧ F.good (bag w) := by simp [tuples]

/-- Proposition 4.3, invariance under arbitrary permutations. -/
theorem tuples_perm {S : Finset V} {k : ℕ} {w : Fin k → V}
    (hw : w ∈ F.tuples S k) (σ : Equiv.Perm (Fin k)) : w ∘ σ ∈ F.tuples S k := by
  obtain ⟨hs,hg⟩ := (F.mem_tuples).mp hw
  exact (F.mem_tuples).mpr ⟨fun i => hs (σ i), (bag_perm w σ).symm ▸ hg⟩

theorem good_of_add {A B : Multiset V} (hd : (A+B).card ≤ d)
    (hg : F.good (A+B)) : F.good A := by
  induction B using Multiset.induction_on with
  | empty => simpa using hg
  | cons x B ih =>
    rw [Multiset.add_cons] at hd hg
    rw [Multiset.card_cons] at hd
    exact ih (by omega) (F.hereditary (by omega) hg)

/-- Proposition 4.3, the number of possible ordered suffixes after a fixed good prefix. -/
theorem card_completions {S : Finset V} (hS : F.Compatible S)
    {A : Multiset V} {k : ℕ} (hA : F.good A) (hin : ∀ x ∈ A, x ∈ S)
    (hd : A.card + k ≤ d) :
    (F.completions S A k).card = ∏ i ∈ range k, (S.card - c (A.card + i)) := by
  classical
  induction k generalizing A with
  | zero =>
    have heq : F.completions S A 0 = {fun i => Fin.elim0 i} := by
      ext w
      simp [hA, funext_iff]
    simp [heq]
  | succ k ih =>
    have hlt : A.card < d := by omega
    let T := S \ F.bad A
    have hT : T.card = S.card - c A.card := by
      rw [show T = S \ F.bad A from rfl, card_sdiff_of_subset (hS A hlt hA hin),
        F.card_bad hlt hA]
    have hgood (x : V) (hx : x ∈ T) : F.good (x ::ₘ A) := by
      exact Classical.not_not.mp (fun h => (mem_sdiff.mp hx).2 ((F.mem_bad hlt hA).2 h))
    let suffix := fun x : V => F.completions S (x ::ₘ A) k
    have hc : (F.completions S A (k+1)).card = (T.sigma suffix).card := by
      apply card_bij' (fun w _ => ⟨w 0, Fin.tail w⟩) (fun p _ => Fin.cons p.1 p.2)
      · intro w _
        exact Fin.cons_self_tail w
      · rintro ⟨x,w⟩ _
        simp
      · intro w hw
        obtain ⟨hwS,hg⟩ := F.mem_completions.mp hw
        have he : A + bag w = (w 0 ::ₘ A) + bag (Fin.tail w) := by
          conv_lhs => rw [← Fin.cons_self_tail w, bag_cons, Multiset.add_cons]
          rw [Multiset.cons_add]
        rw [he] at hg
        have ha := F.good_of_add (A := w 0 ::ₘ A) (B := bag (Fin.tail w))
          (by simp; omega) hg
        exact mem_sigma.mpr ⟨mem_sdiff.mpr ⟨hwS 0, fun h => (F.mem_bad hlt hA).mp h ha⟩,
          F.mem_completions.mpr ⟨fun i => hwS i.succ, hg⟩⟩
      · intro p hp
        obtain ⟨hx,hsuf⟩ := mem_sigma.mp hp
        obtain ⟨hwS,hg⟩ := F.mem_completions.mp hsuf
        refine F.mem_completions.mpr ⟨?_, ?_⟩
        · exact Fin.forall_fin_succ.mpr ⟨by simpa using (mem_sdiff.mp hx).1,
            fun i => by simpa using hwS i⟩
        · simpa [bag_cons, Multiset.add_cons, Multiset.cons_add] using hg

    rw [hc, card_sigma, prod_range_succ']
    have ht (x : V) (hx : x ∈ T) : (suffix x).card =
        ∏ i ∈ range k, (S.card - c (A.card + (i+1))) := by
      apply (ih (hgood x hx) (fun y hy => ?_) (by simp; omega)).trans
      · simp [Nat.add_comm, Nat.add_left_comm]
      · rcases Multiset.mem_cons.mp hy with rfl|hy
        · exact (mem_sdiff.mp hx).1
        · exact hin y hy
    simpa [ht, hT, Nat.mul_comm] using (sum_congr rfl ht)

theorem card_tuples {S : Finset V} (hS : F.Compatible S) {k : ℕ} (hk : k ≤ d) :
    (F.tuples S k).card = ∏ i ∈ range k, (S.card - c i) := by
  simpa [tuples] using F.card_completions hS F.zero_good (by simp) (by simpa using hk : (0 : Multiset V).card + k ≤ d)

end Forbidding
end KKEntropy
