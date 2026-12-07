import ConvexHoles.SignatureWedgeRules

namespace ConvexHoles
open SignatureLiteral SignatureObstruction
open scoped Classical
noncomputable section

/-- A hypothetical divided configuration of convex left vertices in a
single vertex cone, without any mixed empty pentagon. -/
structure ConeCounterexample (l r : ℕ) where
  table : SignatureObstruction l r
  convex : ¬LeftTriangleWitness (l:=l) (r:=r) (extendSigns table.sign)
  apex : ∃ c u v,table.ClosedCone c u v

inductive ConeRule where
  | common (rule : SignRule)
  | convexTriangle (p a b c : ℕ)
  | coneOrientation (c u v : ℕ)
  | coneSide (c u v p : ℕ) (side : Bool)
  | chooseCone

namespace ConeRule

def clause (l r : ℕ) : ConeRule → List SignatureLiteral
  | .common rule => rule.clause l r
  | .convexTriangle p a b c => (triangleSides p a b c).map flip
  | .coneOrientation c u v => [⟨.cone c u v,false⟩,directed c u v]
  | .coneSide c u v p last => [⟨.cone c u v,false⟩,wedgeSide c u v p last]
  | .chooseCone => (List.range l).flatMap (coneChoices l)

def eligible (l r : ℕ) : ConeRule → Bool
  | .common .chooseTriangle => false
  | .common rule => rule.eligible l r
  | .convexTriangle p a b c => p<l && a<l && b<l && c<l
  | .coneSide c u v p _ => p<l+r && p != c && p != u && p != v
  | _ => true

theorem sound {l r : ℕ} (C : ConeCounterexample l r) (rule : ConeRule)
    (ok : rule.eligible l r=true) : ValidSignatureClause (C.table.atom true) (rule.clause l r) := by
  cases rule with
  | common rule =>
    apply rule.sound C.table true
    · cases rule <;> simp_all [eligible]
    · rintro rfl
      contradiction
  | convexTriangle p a b c =>
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
    let ix (a : ℕ) (al : a<l) : Fin (l+r) := ⟨a,by omega⟩
    obtain ⟨⟨⟨pl,al⟩,bl⟩,cl⟩ := ok
    exact C.table.convex_triangle_clause true C.convex (ix p pl) (ix a al) (ix b bl) (ix c cl) pl al bl cl
  | coneOrientation c u v => exact C.table.cone_orientation_clause true c u v
  | coneSide c u v p side =>
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
    exact C.table.cone_side_clause true c u v p side ok.1.1.1 ok.1.1.2 ok.1.2 ok.2
  | chooseCone =>
    obtain ⟨c,u,v,h⟩ := C.apex
    have ne : c.val≠u.val ∧ c.val≠v.val ∧ u.val≠v.val := by
      have ori := h.2.2.2.1
      unfold extendSigns at ori
      split at ori
      · contradiction
      · rename_i distinct
        simpa [Fin.val_inj,not_or,and_assoc,and_left_comm,and_comm] using distinct
    refine ⟨⟨.cone c.val u.val v.val,true⟩,?_,⟨c,u,v,rfl,rfl,rfl,h⟩⟩
    refine List.mem_flatMap.mpr ⟨c.val,List.mem_range.mpr h.1,List.mem_flatMap.mpr
      ⟨u.val,List.mem_range.mpr h.2.1,List.mem_filterMap.mpr ⟨v.val,List.mem_range.mpr h.2.2.1,?_⟩⟩⟩
    simp [ne.1,ne.2.1,ne.2.2]

theorem register {l r : ℕ} (C : ConeCounterexample l r) (rule : ConeRule) (ys : List SignatureLiteral)
    (ok : rule.eligible l r=true) (incl : (rule.clause l r).all (fun x=>ys.contains x)=true) :
    ContradictSignatureClause (C.table.atom true) ys :=
  contradict_signature_clause _ incl (rule.sound C ok)

end ConeRule
end
end ConvexHoles
