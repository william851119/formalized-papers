import ConvexHoles.SignatureRuleCheck

namespace ConvexHoles
open SignatureLiteral SignatureObstruction
noncomputable section

/-- Every ten-point orientation table satisfying the four-point constraints
contains a certified empty five-cycle. No separation or convexity hypothesis
on either color is used in Harborth's result. -/
def UncoloredFive (n : ℕ) : Prop :=
  ∀ σ : Fin n → Fin n → Fin n → Bool, SortedPacketConstraints σ →
    ∃ w : Fin 5 ↪ Fin n, FiveCycleCertificate (extendSigns σ) w

structure UncoloredCounterexample (n : ℕ) where
  sign : Fin n → Fin n → Fin n → Bool
  packets : SortedPacketConstraints sign
  noCycle : ¬∃ w : Fin 5 ↪ Fin n, FiveCycleCertificate (extendSigns sign) w

namespace UncoloredCounterexample

def asSplit {l r : ℕ} (B : UncoloredCounterexample (l+r)) : SignatureObstruction l r :=
  ⟨B.sign,B.packets,fun ⟨w,_,hole⟩ => B.noCycle ⟨w,hole⟩⟩

theorem register {l r : ℕ} (B : UncoloredCounterexample (l+r)) (rule : SignRule)
    (ys : List SignatureLiteral) (ok : rule.eligible l r = true)
    (geometric : (match rule with | .chooseTriangle => false | _ => true) = true)
    (incl : (rule.clause l r).all (fun x => ys.contains x) = true) :
    ContradictSignatureClause ((asSplit (l:=l) (r:=r) B).atom false) ys := by
  apply contradict_signature_clause _ incl
  apply rule.sound _ _ ok
  intro eq
  subst rule
  contradiction

end UncoloredCounterexample

theorem uncolored_of_no_counterexample {n : ℕ} (proof : UncoloredCounterexample n → False) :
    UncoloredFive n := by
  intro σ pack
  by_contra none
  exact proof ⟨σ,pack,none⟩

end
end ConvexHoles
