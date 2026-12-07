import ConvexHoles.SignatureWedgeClauses

namespace ConvexHoles
open SignatureLiteral SignatureObstruction
open scoped Classical
noncomputable section

inductive WedgeRule where
  | common (rule : SignRule)
  | convexTriangle (p a b c : ℕ)
  | coneOrientation (c u v : ℕ)
  | coneSide (c u v p : ℕ) (side : Bool)
  | sectorOrientation (c u v : ℕ)
  | sectorCone (c u v : ℕ)
  | sectorEmpty (c u v p : ℕ)
  | tripleSector (c u v x y z : ℕ)
  | tripleSide (c u v x y z : ℕ) (j : Fin 3) (side : Bool)
  | chooseSector

namespace WedgeRule
def tripleIndex (c u v x y z i : ℕ) (b : Bool) : WedgeRule := .tripleSide c u v x y z (Fin.ofNat 3 i) b

def clause (l r : ℕ) : WedgeRule → List SignatureLiteral
  | .common s => s.clause l r
  | .convexTriangle p a b c => (triangleSides p a b c).map flip
  | .coneOrientation c u v => [⟨.cone c u v,false⟩,directed c u v]
  | .coneSide c u v p side => [⟨.cone c u v,false⟩,wedgeSide c u v p side]
  | .sectorOrientation c u v => [⟨.sector c u v,false⟩,directed c u v]
  | .sectorCone c u v => ⟨.sector c u v,false⟩ :: coneChoices l c
  | .sectorEmpty c u v p => [⟨.sector c u v,false⟩,(directed c u p).flip,(directed c p v).flip]
  | .tripleSector c u v x y z => [⟨.triple c u v x y z,false⟩,⟨.sector c u v,true⟩]
  | .tripleSide c u v x y z j b => [⟨.triple c u v x y z,false⟩,wedgeSide c u v (tripleLabel x y z j) b]
  | .chooseSector => tripleChoices l r

def eligible (l r : ℕ) (convex single : Bool) : WedgeRule → Bool
  | .common .chooseTriangle => false
  | .common s => s.eligible l r
  | .convexTriangle p a b c => convex && p<l && a<l && b<l && c<l
  | .coneSide c u v p _ => p<l+r && p != c && p != u && p != v
  | .sectorCone .. => single
  | .sectorEmpty c u v p => p<l && p != c && p != u && p != v
  | _ => true

theorem sound {l r : ℕ} {cv single : Bool} (B : WedgeCounterexample l r cv single) (rule : WedgeRule)
    (ok : eligible l r cv single rule = true) :
    ValidSignatureClause (B.table.atom single) (rule.clause l r) := by
  cases rule with
  | common s =>
    have valid : s.eligible l r = true := by cases s <;> simp_all [eligible]
    apply s.sound B.table single valid
    intro eq
    subst s
    contradiction
  | convexTriangle p a b c =>
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
    let toI (v : ℕ) (h : v<l) : Fin (l+r) := ⟨v,by omega⟩
    have ha := ok.1.1.2
    have hb := ok.1.2
    have hc := ok.2
    have hp := ok.1.1.1.2
    exact B.table.convex_triangle_clause single (B.convex ok.1.1.1.1)
      (toI p hp) (toI a ha) (toI b hb) (toI c hc) hp ha hb hc
  | coneOrientation c u v => exact B.table.cone_orientation_clause single c u v
  | coneSide c u v p side =>
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
    exact B.table.cone_side_clause single c u v p side ok.1.1.1 ok.1.1.2 ok.1.2 ok.2
  | sectorOrientation c u v => exact B.table.sector_orientation_clause single c u v
  | sectorCone c u v =>
    change single = true at ok
    subst single
    exact B.table.sector_cone_choices c u v
  | sectorEmpty c u v p =>
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
    exact B.table.sector_empty_clause single c u v p ok.1.1.1 ok.1.1.2 ok.1.2 ok.2
  | tripleSector c u v x y z => exact B.table.triple_sector_clause single c u v x y z
  | tripleSide c u v x y z j side => exact B.table.triple_side_clause single c u v x y z j side
  | chooseSector => exact B.table.triple_choices single B.offending

theorem register {l r : ℕ} {cv single : Bool} (B : WedgeCounterexample l r cv single) (rule : WedgeRule)
    (ys : List SignatureLiteral) (ok : rule.eligible l r cv single = true)
    (incl : (rule.clause l r).all (fun x => ys.contains x) = true) :
    ContradictSignatureClause (B.table.atom single) ys :=
  contradict_signature_clause _ incl (rule.sound B ok)

end WedgeRule

theorem finite_wedge_of_no_counterexample {l r : ℕ} {cv single : Bool}
    (refute : WedgeCounterexample l r cv single → False) : FiniteWedgeBound l r cv single := by
  intro σ pack convex c u v sector one many
  by_contra none
  exact refute ⟨⟨σ,pack,none⟩,convex,c,u,v,⟨sector,one⟩,many⟩

end
end ConvexHoles
