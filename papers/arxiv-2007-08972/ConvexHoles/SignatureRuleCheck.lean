import ConvexHoles.SignatureTriangleChoices

namespace ConvexHoles
open SignatureLiteral SignatureObstruction
open scoped Classical
noncomputable section

/-- The source hypotheses of the independently checked eleven-label case. -/
structure FourteenCounterexample (l r : ℕ) where
  table : SignatureObstruction l r
  witness : LeftTriangleWitness (l:=l) (r:=r) (extendSigns table.sign)

inductive SignRule where
  | packet (a b c d : ℕ) (s t u v : Bool)
  | triangleSide (p a b c : ℕ) (k : Fin 4)
  | chooseTriangle
  | polygonSide (w : CycleLabels) (p : ℕ) (i : Fin 5)
  | polygon (w : CycleLabels)

namespace SignRule

def triangleIndex (p a b c k : ℕ) : SignRule := .triangleSide p a b c (Fin.ofNat 4 k)
def edgeIndex (w : CycleLabels) (p i : ℕ) : SignRule := .polygonSide w p (Fin.ofNat 5 i)
def clause (l r : ℕ) : SignRule → List SignatureLiteral
  | .packet a b c d s t u v => packetClause a b c d s t u v
  | .triangleSide p a b c k => [⟨.triangle p a b c,false⟩,(triangleSides p a b c)[k.val]'(by simp [triangleSides])]
  | .chooseTriangle => canonicalTriangles l
  | .polygonSide w p i => [⟨.inside w p,false⟩,directed (w.get i) (w.get (i+1)) p]
  | .polygon w => blockedClause (l+r) w

/-- Executable local side conditions. Checking these on each concrete
registration ties the input clauses to the two-color problem. -/
def eligible (l r : ℕ) : SignRule → Bool
  | .packet a b c d s t u v => a < b && b < c && c < d && d < l+r &&
      !((s != u || t == s) && (s != v || (t == s && u == s)) && (t != v || u == t))
  | .polygon w =>
    let labels := List.finRange 5
    labels.all (fun i => w.get i < l+r) &&
    labels.all (fun i => labels.all fun j => w.get i != w.get j || i == j) &&
    labels.any (fun i => w.get i < l) && labels.any (fun j => l ≤ w.get j)
  | _ => true

theorem sound {l r : ℕ} (S : SignatureObstruction l r) (mode : Bool) (rule : SignRule)
    (ok : rule.eligible l r = true)
    (witness : rule = .chooseTriangle → LeftTriangleWitness (l:=l) (r:=r) (extendSigns S.sign)) :
    ValidSignatureClause (S.atom mode) (rule.clause l r) := by
  cases rule with
  | packet a b c d s t u v =>
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
    apply S.packet_clause mode ok.1.1.1.1 ok.1.1.1.2 ok.1.1.2 ok.1.2
    rcases ok with ⟨_,h⟩
    cases s <;> cases t <;> cases u <;> cases v <;> simp_all [PacketAllowed]
  | triangleSide p a b c i => exact S.triangle_clause mode p a b c i
  | chooseTriangle => exact S.triangle_choices mode (witness rfl)
  | polygonSide w p i => exact S.polygon_edge_clause mode w p i
  | polygon w =>
    simp only [eligible,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,List.mem_finRange,
      forall_true_left,true_and,decide_eq_true_eq,Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at ok
    apply S.polygon_block_clause mode w ok.1.1.1 _ ok.1.2 ok.2
    intro i j eq
    exact (ok.1.1.2 i j).resolve_left (not_not_intro eq)

theorem register {l r : ℕ} (B : FourteenCounterexample l r) (rule : SignRule) (ys : List SignatureLiteral)
    (ok : rule.eligible l r = true)
    (incl : (rule.clause l r).all (fun x => ys.contains x) = true) :
    ContradictSignatureClause (B.table.atom false) ys :=
  contradict_signature_clause _ incl (rule.sound B.table false ok (fun _ => B.witness))

end SignRule

theorem finite_fourteen_of_no_counterexample {l r : ℕ} (refute : FourteenCounterexample l r → False) :
    FiniteDividedFromLeft l r := by
  intro σ pack witness
  by_contra none
  exact refute ⟨⟨σ,pack,none⟩,witness⟩

end
end ConvexHoles
