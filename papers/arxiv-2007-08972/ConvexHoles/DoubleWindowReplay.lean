import ConvexHoles.DoubleWindowRules
import ConvexHoles.SignatureRup

namespace ConvexHoles.DoubleWindowReplay
open Lean Elab Command SignatureRup

private def readRule (row : Array Int) : Except String Expr := do
  match row.toList with
  | [1,a,b,c] => return appNat ``DoubleWindowRule.increasing #[a,b,c]
  | [2,a,b] => return appNat ``DoubleWindowRule.separation #[a,b]
  | [3,a,b,c,d,p,q,s,t] => return mkAppN (appNat ``DoubleWindowRule.packet #[a,b,c,d]) (#[p,q,s,t].map fun x => boolE (x != 0))
  | [4,k] => return appNat ``DoubleWindowRule.turn #[k]
  | [5] => return mkConst ``DoubleWindowRule.outside
  | [6,a,b,c,d,e,p,j] => return mkApp3 (mkConst ``DoubleWindowRule.edge) (cycle #[a,b,c,d,e]) (mkNatLit p.toNat) (mkNatLit j.toNat)
  | [7,a,b,c,d,e] => return mkApp (mkConst ``DoubleWindowRule.polygon) (cycle #[a,b,c,d,e])
  | _ => throw s!"unrecognized adjacent-wedge clause {row}"

elab "check_double_window " name:ident first:num limit:num file:str : command => do
  let problem : Problem := {
    context := mkConst ``DoubleWindowCounter
    holds := fun ctx atom => mkApp2 (mkConst ``DoubleWindowCounter.evaluate) ctx atom
    register := fun ctx rule lits => mkAppN (mkConst ``DoubleWindowRule.register) #[ctx,rule,lits,trueRfl,trueRfl] }
  check ((← getCurrNamespace) ++ name.getId) problem first.getNat limit.getNat file.getString readRule

end ConvexHoles.DoubleWindowReplay
