import EvenDegeneracy.Stars.Classification

namespace EvenDegeneracy.Stars
open Finset Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s N : ℕ}

omit [Fintype V] in
private theorem restrict_iff {U A : Finset (Pair V)} {X Y : Pair V→Bit}
    (observed : ∀e,e∉U → X e=Y e) :
    parity X A=parity Y A ↔ parity X (A∩U)=parity Y (A∩U) := by
  have outside : parity X (A\U) = parity Y (A\U) :=
    sum_congr rfl fun e h => observed e (mem_sdiff.mp h).2
  rw [parity_restrict X A U,parity_restrict Y A U,outside]
  exact add_left_inj _

namespace Side
variable (D : Side V s N) (η : ℕ)

def principalQueries (X : Pair V→Bit) (v : V) := parity X (forward v)
def auxiliaryQueries (X : Pair V→Bit) (v : V) (j : D.visits v) := parity X (D.qRow j.val v)
def principalReduced (X : Pair V→Bit) (v : D.leftOutside η) := parity X (D.pRow η v.val)
def rightReduced (X : Pair V→Bit) (v : D.rightOutside η) := parity X (D.q₀ η v.val)
def earlyReduced (X : Pair V→Bit) (v : D.early η) := parity X (D.q₁ η v.val)
def lateReduced (X : Pair V→Bit) (v : D.late η) := parity X (D.q₂ η v.val)

private theorem prin_iff {X Y : Pair V→Bit} (obs : ∀e,e∉D.unobserved η → X e=Y e) :
    principalQueries X=principalQueries Y ↔ D.principalReduced η X=D.principalReduced η Y := by
  constructor
  · intro h
    funext v
    exact (restrict_iff obs).mp (congrFun h v.val)
  · intro h
    funext v
    apply (restrict_iff obs).mpr
    by_cases inside : v∈D.leftOutside η
    · exact congrFun h ⟨v,inside⟩
    · simp [D.forward_empty η inside,parity]

/-- Claim 5.15. With the exposed edges and the prescribed star parities fixed,
the original queries and the four reduced families determine each other. -/
theorem claim5_15 {X Y : Pair V→Bit} (sep : 2*η≤N) (sn : s≤N)
    (obs : ∀e,e∉D.unobserved η → X e=Y e)
    (deg : ∀v∈D.exposed η, parity X (star v D.kept)=parity Y (star v D.kept)) :
    (principalQueries X=principalQueries Y ∧ D.auxiliaryQueries X=D.auxiliaryQueries Y) ↔
      (D.principalReduced η X=D.principalReduced η Y ∧ D.rightReduced η X=D.rightReduced η Y ∧
        D.earlyReduced η X=D.earlyReduced η Y ∧ D.lateReduced η X=D.lateReduced η Y) := by
  rw [D.prin_iff η obs]
  apply and_congr_right
  intro _
  constructor
  · intro h
    have atRow (v : V) (j : D.visits v) (S : Finset (Pair V))
        (eq : D.qRow j.val v ∩ D.unobserved η=S) : parity X S=parity Y S := by
      rw [←eq]
      exact (restrict_iff obs).mp (congrFun (congrFun h v) j)
    refine ⟨?_,?_,?_⟩
    · funext v
      obtain ⟨j,vis⟩ := D.visit_exists (D.right_active η v.prop) sn
      exact atRow v ⟨j,vis⟩ _ (D.eq5_7 η v.prop (mem_filter.mp vis).2 sep)
    · funext v
      obtain ⟨j,vis⟩ := D.visit_exists (D.early_active η v.prop) sn
      exact atRow v ⟨j,vis⟩ _ (D.eq5_8 η v.prop (mem_filter.mp vis).2 sep)
    · funext v
      obtain ⟨j,vis⟩ := D.visit_exists (D.late_active η v.prop) sn
      exact atRow v ⟨j,vis⟩ _ (D.eq5_9 η v.prop (mem_filter.mp vis).2 sep)
  · rintro ⟨right,early,late⟩
    funext v j
    have visit := (mem_filter.mp j.prop).2
    apply (restrict_iff obs).mpr
    by_cases vR : v∈D.rightOutside η
    · rw [D.eq5_7 η vR visit sep]; exact congrFun right ⟨v,vR⟩
    by_cases vP : v∈D.early η
    · rw [D.eq5_8 η vP visit sep]; exact congrFun early ⟨v,vP⟩
    by_cases vL : v∈D.late η
    · rw [D.eq5_9 η vL visit sep]; exact congrFun late ⟨v,vL⟩
    by_cases keep : v∈D.kept
    · have exposed : v∈D.exposed η := by_contra fun neg => vR (mem_sdiff.mpr ⟨keep,neg⟩)
      rw [D.q_exposed_center η exposed visit sep]
      exact (restrict_iff obs).mp (deg v exposed)
    · simp [D.q_unlisted η keep vP vL visit sep,parity]

end Side
end
end EvenDegeneracy.Stars
