import HypergraphJoints.ConeBoundary

namespace HypergraphJoints.Cone

/-- Existence of the finite maximum for every pattern in Definition 1.3. -/
def PrintedFiniteMaximum : Prop := ∀d (H : Finset (Finset (Fin d))) n,
  ∃M,IsGreatest (attainable H 0 n) M

theorem not_printedFiniteMaximum : ¬PrintedFiniteMaximum := by
  intro all
  obtain ⟨M,top⟩:=all 1 ∅ 1
  exact isolated_singleton_unbounded (d:=1) (t:=0) rfl ⟨M,top.2⟩

end HypergraphJoints.Cone
