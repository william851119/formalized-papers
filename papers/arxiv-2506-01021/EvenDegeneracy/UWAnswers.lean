import EvenDegeneracy.UWProcess

namespace EvenDegeneracy.UW
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [LinearOrder V] {s : ℕ}

/-- The parity and individual edge answers recorded in a round of Definition 4.1. -/
def Agrees (G H : SimpleGraph V) (r : Round V) : Prop :=
  (Even (neighborCount G r.remaining r.pivot) ↔ Even (neighborCount H r.remaining r.pivot)) ∧
  ∀w∈r.tested, (G.Adj r.pivot w ↔ H.Adj r.pivot w) ∧
    (Even (neighborCount G r.remaining w) ↔ Even (neighborCount H r.remaining w))

theorem round_eq_of_agrees (G H : SimpleGraph V) (B : Fin s → Finset V) (hs : 0<s)
    (S : Finset V) (q : ℕ) (u : V) (same : Agrees G H (round G B hs S q u)) :
    round G B hs S q u = round H B hs S q u := by
  obtain ⟨pivot,tests⟩ := same
  simp only [round_pivot,round_remaining] at pivot tests
  by_cases even : Even (neighborCount G S u)
  · simp [round,even,pivot.mp even]
  · have oddH := mt pivot.mpr even
    rw [round_tested,if_neg even] at tests
    have good : candidates G S (blockAt B hs q ∩ S) u = candidates H S (blockAt B hs q ∩ S) u := by
      ext w
      simp only [candidates,mem_filter]
      constructor <;> rintro ⟨mem,adj,par⟩
      · exact ⟨mem,(tests w mem).1.mp adj,(tests w mem).2.mp par⟩
      · exact ⟨mem,(tests w mem).1.mpr adj,(tests w mem).2.mpr par⟩
    simp only [round,if_neg even,if_neg oddH,good]

/-- Fixing the answers along one graph's transcript fixes the entire adaptive experiment. -/
theorem trace_eq_of_agrees (G H : SimpleGraph V) (B : Fin s → Finset V) (hs : 0<s)
    (S : Finset V) (q : ℕ) (targets : List V)
    (same : ∀ r ∈ trace G B hs S q targets, Agrees G H r) :
    trace G B hs S q targets = trace H B hs S q targets := by
  induction targets generalizing S q with
  | nil => rfl
  | cons u us ih =>
    rw [trace] at same ⊢
    rw [trace]
    have first := round_eq_of_agrees G H B hs S q u (same _ List.mem_cons_self)
    rw [←first]
    congr 1
    cases step : (round G B hs S q u).move with
    | failed => rfl
    | alone =>
      simp only [step] at same
      exact ih _ _ (fun r hr=>same r (List.mem_cons_of_mem _ hr))
    | pair w =>
      simp only [step] at same
      exact ih _ _ (fun r hr=>same r (List.mem_cons_of_mem _ hr))

end
end EvenDegeneracy.UW
