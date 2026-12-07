import ConvexHoles.SignatureWedgeRules
import ConvexHoles.SignatureTrace
import Lean

namespace ConvexHoles.WedgeExhaustion
open Lean Elab Command SignatureObstruction

/-- The source clause enumerates the offending triples in their defining
order. Identical lists need only one equality check, including at 6+5
where there are 1,200 choices. -/
theorem exhaustive {l r : ℕ} {convex single : Bool}
    (B : WedgeCounterexample l r convex single) (xs : List SignatureLiteral)
    (order : tripleChoices l r = xs) : ContradictSignatureClause (B.table.atom single) xs := by
  subst xs
  apply contradict_signature_clause _ _ (B.table.triple_choices single B.offending)
  exact List.all_eq_true.mpr (fun x hx=>by simpa using hx)

elab "check_wedge_exhaustion " name:ident caseId:num left:num right:num row:num file:str : command => do
  unless [15, 16, 17].contains caseId.getNat do throwError "unknown wedge case"
  let cert ← SignatureTrace.read file.getString
  let id := row.getNat
  let some data := cert.rows.find? (fun xs => xs[0]? == some (.ofNat id))
    | throwError "missing enumeration clause {id}"
  let cut := data.extract 1 data.size
  let ids := cut.takeWhile (· != 0)
  unless cut.size == ids.size+2 && cut[ids.size]! == 0 && cut[ids.size+1]! == 0 do
    throwError "expected a source clause"
  let pre := (← getCurrNamespace) ++ name.getId
  let l := mkNatLit left.getNat
  let r := mkNatLit right.getNat
  let ctx := Expr.fvar ⟨.num `scope 0⟩
  let convex := mkConst (if caseId.getNat == 16 then ``Bool.false else ``Bool.true)
  let single := mkConst (if caseId.getNat == 17 then ``Bool.true else ``Bool.false)
  let ctxType := mkAppN (mkConst ``WedgeCounterexample) #[l,r,convex,single]
  let tyLit := mkConst ``SignatureLiteral
  let mut xs := mkApp (mkConst ``List.nil [.zero]) tyLit
  let mut conclusion := mkConst ``False
  for k in ids.reverse do
    unless k>0 do throwError "negative enumeration literal"
    let some atom := cert.atoms[k.toNat-1]? | throwError "missing atom {k}"
    unless atom.size == 7 && atom[0]! == 6 do throwError "wrong triple label"
    let triple := mkAppN (mkConst ``SignatureAtom.triple) ((atom.extract 1 7).map (fun x=>mkNatLit x.toNat))
    let literal := mkApp2 (mkConst ``SignatureLiteral.mk) triple (mkConst ``Bool.true)
    xs := mkApp3 (mkConst ``List.cons [.zero]) tyLit literal xs
    let index := (pre ++ `Atoms).str ("a" ++ toString k.toNat)
    conclusion := .forallE .anonymous (mkApp (mkConst ``Not) (mkApp (mkConst index) ctx)) conclusion .default
  let refl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkApp (mkConst ``List [.zero]) tyLit) xs
  let proof := mkAppN (mkConst ``exhaustive) #[l,r,convex,single,ctx,xs,refl]
  let decl : TheoremVal := {
    name := pre.str ("r" ++ toString id)
    levelParams := []
    type := .forallE `B ctxType (conclusion.abstract #[ctx]) .default
    value := .lam `B ctxType (proof.abstract #[ctx]) .default }
  liftCoreM <| addDecl (.thmDecl decl)

end ConvexHoles.WedgeExhaustion
