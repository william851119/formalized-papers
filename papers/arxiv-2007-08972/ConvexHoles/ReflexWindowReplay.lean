import ConvexHoles.ReflexWindowRules
import ConvexHoles.SignatureRup

namespace ConvexHoles.ReflexWindow
open Lean Elab Command SignatureRup

private def readRule (row : Array Int) : Except String Expr := do
  match row.toList with
  | [1,a,b,c] => return appNat ``Rule.increasing #[a,b,c]
  | [2,a,b] => return appNat ``Rule.separation #[a,b]
  | [3,a,b,c,d,p,q,s,t] => return mkAppN (appNat ``Rule.packet #[a,b,c,d]) (#[p,q,s,t].map fun x=>boolE (x != 0))
  | [4,k] => return appNat ``Rule.shape #[k]
  | [6,a,b,c,d,e,p,j] => return mkApp3 (mkConst ``Rule.edge) (cycle #[a,b,c,d,e]) (mkNatLit p.toNat) (mkNatLit j.toNat)
  | [7,a,b,c,d,e,k,h] => return mkApp3 (mkConst ``Rule.polygon) (cycle #[a,b,c,d,e]) (mkNatLit k.toNat) (boolE (h != 0))
  | [8,a,b] => return appNat ``Rule.direction #[a,b]
  | [9,p,a,b,c] => return appNat ``Rule.convex #[p,a,b,c]
  | [10,p,u,v] => return appNat ``Rule.oriented #[p,u,v]
  | [11,p,u,v,b,j] => return appNat ``Rule.triangle #[p,u,v,b,j]
  | [12,p,u,v,a] => return appNat ``Rule.empty #[p,u,v,a]
  | [13] => return mkConst ``Rule.choice
  | _ => throw s!"unrecognized reflex-window rule {row}"

elab "check_reflex_window " name:ident first:num limit:num file:str : command => do
  let P : Problem := {
    context := mkConst ``Counter
    holds := fun ctx atom=>mkApp2 (mkConst ``Counter.evaluate) ctx atom
    register := fun ctx rule lits=>mkAppN (mkConst ``Rule.register) #[ctx,rule,lits,trueRfl,trueRfl] }
  check ((←getCurrNamespace) ++ name.getId) P first.getNat limit.getNat file.getString readRule

end ConvexHoles.ReflexWindow
