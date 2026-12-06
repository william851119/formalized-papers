import GLS.Induction

namespace GLS
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The two cases of the displayed neighborhood-deletion recurrence on page two. -/
theorem deletion_cases (G : SimpleGraph V) [DecidableRel G.Adj] (t Δ a b : ℕ) (v : V)
    (size : Fintype.card V=a*(Δ+1)+b) (hb : b≤Δ) (hv : G.degree v ≤ Δ)
    (good : (touching G t v).card≤(G.degree v+1).choose t)
    (smaller : ((G.induce (outside G v)).cliqueFinset t).card ≤
      extremalCount (Δ+1) t (Fintype.card (outside G v))) :
    let c := G.degree v+1
    (c≤b → (G.cliqueFinset t).card ≤ c.choose t+a*(Δ+1).choose t+(b-c).choose t) ∧
    (b<c → (G.cliqueFinset t).card ≤ c.choose t+(a-1)*(Δ+1).choose t+(b+(Δ+1)-c).choose t) := by
  let c := G.degree v+1
  let n := Fintype.card (outside G v)
  have ct : n+c=a*(Δ+1)+b := (card_deletion G v).trans size
  have hc : c≤Δ+1 := by dsimp [c]; omega
  have bound : (G.cliqueFinset t).card ≤ c.choose t + extremalCount (Δ+1) t n := by
    rw [clique_deletion G t v]
    exact Nat.add_le_add good smaller
  change (_ → _ ≤ c.choose t+_+_) ∧ (_ → _ ≤ c.choose t+_+_)
  constructor
  · intro h
    have hn : n=a*(Δ+1)+(b-c) := by omega
    rw [hn,extremalCount_parts _ _ _ _ (by omega) (by omega)] at bound
    simpa only [Nat.add_assoc] using bound
  · intro h
    have ha : a≠0 := by rintro rfl; simp at ct; omega
    have ha' : a=(a-1)+1 := by omega
    have hm : a*(Δ+1)=(a-1)*(Δ+1)+(Δ+1) := by
      conv_lhs => rw [ha',Nat.add_mul,Nat.one_mul]
    have hn : n=(a-1)*(Δ+1)+(b+(Δ+1)-c) := by omega
    rw [hn,extremalCount_parts _ _ _ _ (by omega) (by omega)] at bound
    simpa only [Nat.add_assoc] using bound

end
end GLS
