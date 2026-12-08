import TightJoints.SetTheory.Questions
import TightJoints.Structural.Hyperplanes
import Mathlib.Analysis.SpecificLimits.Basic

namespace TightJoints.Structural
open KKEntropy.Joints CliquePowers Finset Filter Topology
open scoped Classical
noncomputable section

/-- The optimality assertion in Example 4.7. The sharp geometric theorem
forces at least twelve lines, over any field. -/
theorem six_joints_lower {K : Type*} [Field K] {L : ℕ} (h : TightJoints.SetTheory.Possible K 4 6 L) :
    12≤L := by
  obtain ⟨C⟩ := h
  have cont : Continuous (fun x : ℝ => realChoose x 4) := by unfold realChoose falling; fun_prop
  obtain ⟨x,hx,eq⟩ := intermediate_value_Icc (by norm_num : (41/8:ℝ)≤6) cont.continuousOn
    (show (6:ℝ)∈Set.Icc (realChoose (41/8) 4) (realChoose 6 4) by
      constructor <;> norm_num [realChoose,falling,prod_range_succ,Nat.factorial])
  have lb := sharp_lines C (by decide) (x:=x) (by exact (show (4:ℝ)≤41/8 by norm_num).trans hx.1) (by simpa using eq.symm)
  have order := (realChoose_strictMono 3 (by decide)).monotoneOn
    (a:=(41/8:ℝ)) (b:=x) (by norm_num) (by change (3:ℝ)-1<x; linarith [hx.1]) hx.1
  have val : (11:ℝ)<realChoose (41/8) 3 := by norm_num [realChoose,falling,prod_range_succ,Nat.factorial]
  have gt : (11:ℝ)<L := by simpa using (val.trans_le (order.trans lb))
  exact_mod_cast gt

/-- Conjecture 4.8, as a statement about a near-extremal sequence. The
existence of the large subfamilies is posed as a conjecture. -/
def Conjecture4_8 (K : Type*) [Field K] (d : ℕ) : Prop :=
  ∀ (J L : ℕ→ℕ) (x : ℕ→ℝ) (C : (n : ℕ)→Configuration K (Fin (J n)) (Fin (L n)) d),
    (∀n,(d:ℝ)≤x n) → (∀n,(L n:ℝ)=realChoose (x n) (d-1)) →
    Tendsto (fun n => (J n:ℝ)/realChoose (x n) d) atTop (𝓝 1) →
    ∃ S : (n : ℕ) → Finset (Fin (J n)),
      Tendsto (fun n => ((S n).card:ℝ)/J n) atTop (𝓝 1) ∧
        ∀n,∀p∈S n,∀q∈S n,∀i j,(C n).pick p i=(C n).pick q j →
          linePlanes (C n) p i=linePlanes (C n) q j

/-- Question 4.10 asks for the maximum of these attainable joint counts. -/
def question4_10_counts (K : Type*) [Field K] (d L : ℕ) : Set ℕ :=
  {J | ∃C : Configuration K (Fin J) (Fin L) d,∀p q,p≠q → ∀i j,C.pick p i=C.pick q j →
    linePlanes C p i≠linePlanes C q j}

end
end TightJoints.Structural
