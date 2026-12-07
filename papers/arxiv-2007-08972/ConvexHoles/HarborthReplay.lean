import ConvexHoles.HarborthRules
import ConvexHoles.SignatureRup

namespace ConvexHoles.HarborthReplay
open Lean Elab Command SignatureRup

private def context := mkApp (mkConst ``UncoloredCounterexample) (mkNatLit 10)

/-- For a blocked pentagon, choose a cut between its first and last
sorted labels. The ten labels and all their orientations stay fixed. -/
private def readRule (row : Array Int) : Except String Expr := do
  let rule ← match row.toList with
    | [1,a,b,c,d,s,t,u,v] => pure (mkAppN (appNat ``SignRule.packet #[a,b,c,d]) (#[s,t,u,v].map fun x => boolE (x != 0)))
    | [5,a,b,c,d,e,p,i] => pure (mkApp2 (mkApp (mkConst ``SignRule.edgeIndex) (cycle #[a,b,c,d,e])) (mkNatLit p.toNat) (mkNatLit i.toNat))
    | [6,a,b,c,d,e] => pure <| mkApp (mkConst ``SignRule.polygon) (cycle #[a,b,c,d,e])
    | _ => throw s!"unknown ten-point geometric rule {row}"
  let left := if row[0]? == some 6 then row[1]!.toNat+1 else 10
  let literalList := mkApp (mkConst ``List [.zero]) (mkConst ``SignatureLiteral)
  let body := mkAppN (mkConst ``UncoloredCounterexample.register)
    #[mkNatLit left,mkNatLit (10-left),mkBVar 1,rule,mkBVar 0,trueRfl,trueRfl,trueRfl]
  return .lam `counter context (.lam `literals literalList body .default) .default

elab "check_ten_points " name:ident first:num limit:num file:str : command => do
  let problem : Problem := {
    context
    holds := fun ctx atom =>
      let split := mkApp3 (mkConst ``UncoloredCounterexample.asSplit) (mkNatLit 10) (mkNatLit 0) ctx
      mkAppN (mkConst ``SignatureObstruction.atom) #[mkNatLit 10,mkNatLit 0,split,boolE false,atom]
    register := fun ctx rule lits => rule.beta #[ctx,lits] }
  check ((← getCurrNamespace) ++ name.getId) problem first.getNat limit.getNat file.getString readRule

end ConvexHoles.HarborthReplay
