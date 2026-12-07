import ConvexHoles.SignatureWedgeRules
import ConvexHoles.SignatureTrace
import Lean

namespace ConvexHoles.SignatureProof
open Lean Elab Command

/-- A compressed RUP trace contains an identifier, its signed literals and
the ordered list of unit-propagation hints. Original rows have no hints. -/
private structure Row where
  id : Nat
  lits : Array Int
  hints : Array Nat
  deriving Inhabited


private def parseRow (xs : Array Int) : Except String Row := do
  if xs.isEmpty then throw "missing row number"
  let lits := (xs.extract 1 xs.size).takeWhile (· != 0)
  return ⟨xs[0]!.toNat,lits,((xs.extract (lits.size+2) (xs.size-1)).map Int.toNat)⟩


private def var (n : Nat) : Expr := .fvar ⟨.num `scope n⟩
private def lamVar (x ty b : Expr) := Expr.lam `h ty (b.abstract #[x]) .default
private def forallVar (x ty b : Expr) := Expr.forallE `h ty (b.abstract #[x]) .default
private def arrow (a b : Expr) := Expr.forallE .anonymous a b .default
private def boolE (v : Bool) : Expr := mkConst (if v then ``Bool.true else ``Bool.false)
private def trueRfl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (boolE true)
private def appNat (n : Name) (xs : Array Int) := mkAppN (mkConst n) (xs.map fun i => mkNatLit i.toNat)
private def cycle (xs : Array Int) := appNat ``CycleLabels.mk (xs.extract 0 5)

private def atomExpr (row : Array Int) : Except String Expr := do
  match row.toList with
  | [1,a,b,c] => return appNat ``SignatureAtom.sign #[a,b,c]
  | [2,p,a,b,c] => return appNat ``SignatureAtom.triangle #[p,a,b,c]
  | [3,a,b,c,d,e,p] => return mkApp2 (mkConst ``SignatureAtom.inside) (cycle #[a,b,c,d,e]) (mkNatLit p.toNat)
  | [4,c,u,v] => return appNat ``SignatureAtom.cone #[c,u,v]
  | [5,c,u,v] => return appNat ``SignatureAtom.sector #[c,u,v]
  | [6,c,u,v,x,y,z] => return appNat ``SignatureAtom.triple #[c,u,v,x,y,z]
  | _ => throw s!"unknown geometric atom {row}"

private def ruleExpr (row : Array Int) : Except String Expr := do
  match row.toList with
  | [1,a,b,c,d,s,t,u,v] => return mkAppN (appNat ``SignRule.packet #[a,b,c,d]) (#[s,t,u,v].map fun x => boolE (x != 0))
  | [2,p,a,b,c,i] => return appNat ``SignRule.triangleIndex #[p,a,b,c,i]
  | [4] => return mkConst ``SignRule.chooseTriangle
  | [5,a,b,c,d,e,p,i] => return mkApp2 (mkApp (mkConst ``SignRule.edgeIndex) (cycle #[a,b,c,d,e])) (mkNatLit p.toNat) (mkNatLit i.toNat)
  | [6,a,b,c,d,e] => return mkApp (mkConst ``SignRule.polygon) (cycle #[a,b,c,d,e])
  | _ => throw s!"unknown geometric rule {row}"

private def wedgeRuleExpr (row : Array Int) : Except String Expr := do
  match row.toList with
  | [3,p,a,b,c] => return appNat ``WedgeRule.convexTriangle #[p,a,b,c]
  | [7,c,u,v] => return appNat ``WedgeRule.coneOrientation #[c,u,v]
  | [8,c,u,v,p,i] => return mkApp (appNat ``WedgeRule.coneSide #[c,u,v,p]) (boolE (i != 0))
  | [9,c,u,v] => return appNat ``WedgeRule.sectorOrientation #[c,u,v]
  | [10,c,u,v] => return appNat ``WedgeRule.sectorCone #[c,u,v]
  | [11,c,u,v,p] => return appNat ``WedgeRule.sectorEmpty #[c,u,v,p]
  | [12,c,u,v,x,y,z] => return appNat ``WedgeRule.tripleSector #[c,u,v,x,y,z]
  | [13,c,u,v,x,y,z,j,i] => return mkApp (appNat ``WedgeRule.tripleIndex #[c,u,v,x,y,z,j]) (boolE (i != 0))
  | [14] => return mkConst ``WedgeRule.chooseSector
  | _ => return mkApp (mkConst ``WedgeRule.common) (← ruleExpr row)

private def addProof (n : Name) (ty proof : Expr) : CoreM Unit :=
  addDecl (.thmDecl {name := n,levelParams := [],type := ty,value := proof})

private def unitProof (refs : Std.HashMap Nat (Array Int × Expr)) (prop : Int → Expr) (row : Row) :
    CoreM Expr := do
  -- Store absolute binder positions while propagating. We can then emit
  -- de Bruijn indices directly, even for a source clause with many literals.
  let mut facts : Std.HashMap Int Nat := {}
  for i in [:row.lits.size] do
    facts := facts.insert (-row.lits[i]!) i
  let mut binders : Array (Expr × Expr) := #[]
  let mut contradiction := none
  for id in row.hints do
    let some (xs,ref) := refs[id]? | throwError "unavailable clause {id} in row {row.id}"
    let mut unknown := none
    let mut positions := #[]
    let depth := row.lits.size+binders.size
    for x in xs do
      if let some pos := facts[-x]? then
        positions := positions.push pos
      else
        if unknown.isSome then throwError "non-unit premise {id} in row {row.id}"
        unknown := some x
        positions := positions.push depth
    match unknown with
    | none =>
      contradiction := some (mkAppN ref (positions.map fun pos => mkBVar (depth-1-pos)))
      break
    | some x =>
      let body := mkAppN ref (positions.map fun pos => mkBVar (depth-pos))
      let lam := Expr.lam `h (prop (-x)) body .default
      let deriv := if x>0 then mkApp2 (mkConst ``Classical.byContradiction) (prop x) lam else lam
      binders := binders.push (prop x,deriv)
      facts := facts.insert x depth
  let some result := contradiction | throwError "no conflict in row {row.id}"
  let mut out := result
  for (t,val) in binders.reverse do
    out := .letE `h t val out false
  for i in [:row.lits.size] do
    let j := row.lits.size-1-i
    out := .lam `h (prop (-row.lits[j]!)) out .default
  return out

private def replay (pre : Name) (caseId l r first limit : Nat) (atoms : Array Expr) (rules : Std.HashMap Nat Expr)
    (rows : Array Row) : CoreM Unit := do
  let le := mkNatLit l
  let re := mkNatLit r
  let ctx := var 0
  let cv := boolE (caseId == 15 || caseId == 17)
  let sing := boolE (caseId == 17)
  let params := if caseId == 14 then #[le,re] else #[le,re,cv,sing]
  let ctxName := if caseId == 14 then ``FourteenCounterexample else ``WedgeCounterexample
  let tableName := if caseId == 14 then ``FourteenCounterexample.table else ``WedgeCounterexample.table
  let register := if caseId == 14 then ``SignRule.register else ``WedgeRule.register
  let ctxType := mkAppN (mkConst ctxName) params
  let obstruction := mkAppN (mkConst tableName) (params.push ctx)
  let sem := mkApp4 (mkConst ``SignatureObstruction.atom) le re obstruction sing
  let atomName := fun (i : Nat) => (pre ++ `Atoms).str ("a" ++ toString i)
  if first == 0 then
    for i in [:atoms.size] do
      addDecl (.defnDecl {name := atomName i,levelParams := [],type := arrow ctxType (mkSort .zero),value := lamVar ctx ctxType (mkApp sem atoms[i]!),hints := .regular 1,safety := .safe})
  let prop := fun (lit : Int) =>
    let p := mkApp (mkConst (atomName lit.natAbs)) ctx
    if lit > 0 then p else mkApp (mkConst ``Not) p
  let litType := mkConst ``SignatureLiteral
  let cons := mkApp (mkConst ``List.cons [.zero]) litType
  let nil := mkApp (mkConst ``List.nil [.zero]) litType
  let mut refs : Std.HashMap Nat (Array Int × Expr) := {}
  for idx in [:min limit rows.size] do
    let row := rows[idx]!
    let name := pre ++ .str .anonymous ("r" ++ toString row.id)
    if idx < first then
      refs := refs.insert row.id (row.lits,mkApp (mkConst name) ctx)
      continue
    let ty := row.lits.foldr (fun (x : Int) rest => arrow (prop (-x)) rest) (mkConst ``False)
    let proof ← if row.hints.isEmpty then do
      let some rule := rules[row.id]? | throwError "unregistered original clause {row.id}"
      let lits := row.lits.foldr (fun (x : Int) acc =>
        mkApp2 cons (mkApp2 (mkConst ``SignatureLiteral.mk) atoms[x.natAbs]! (boolE (x>0))) acc) nil
      pure (mkAppN (mkConst register) (params ++ #[ctx,rule,lits,trueRfl,trueRfl]))
    else unitProof refs prop row
    addProof name (forallVar ctx ctxType ty) (lamVar ctx ctxType proof)
    refs := refs.insert row.id (row.lits,mkApp (mkConst name) ctx)
  if limit < rows.size then return ()
  let last := rows.back!
  if !last.lits.isEmpty then throwError "last clause is nonempty"
  let unsat := pre ++ .str .anonymous ("r" ++ toString last.id)
  let conclusion := if caseId == 14 then ``FiniteDividedFromLeft else ``FiniteWedgeBound
  let fromFalse := if caseId == 14 then ``finite_fourteen_of_no_counterexample else ``finite_wedge_of_no_counterexample
  addProof (pre ++ `finite) (mkAppN (mkConst conclusion) params)
    (mkAppN (mkConst fromFalse) (params.push (mkConst unsat)))

/-- The atom and rule metadata are untrusted. Each original clause is
checked against a proved geometric rule. Every learned clause is then
derived from those theorems by ordinary implication and contradiction. -/
elab "check_divided_signature " name:ident which:num left:num right:num first:num limit:num file:str : command => do
  let caseId := which.getNat
  unless [14,15,16,17].contains caseId do throwError "unknown small signature problem {caseId}"
  let data ← SignatureTrace.read file.getString
  let atoms ← ofExcept <| data.atoms.mapM atomExpr
  let mut rules : Std.HashMap Nat Expr := {}
  for item in data.rules do
    let rule := if caseId == 14 then ruleExpr else wedgeRuleExpr
    rules := rules.insert item[0]!.toNat (← ofExcept <| rule (item.extract 1 item.size))
  let rows ← ofExcept <| data.rows.mapM parseRow
  liftCoreM (replay ((← getCurrNamespace) ++ name.getId) caseId left.getNat right.getNat first.getNat limit.getNat
    (#[mkConst ``SignatureAtom.zero] ++ atoms) rules rows)

end ConvexHoles.SignatureProof
