import ConvexHoles.SignatureClauseRules
import ConvexHoles.SignatureTrace
import Lean

namespace ConvexHoles.SignatureRup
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
def boolE (v : Bool) : Expr := mkConst (if v then ``Bool.true else ``Bool.false)
def trueRfl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (boolE true)
def appNat (n : Name) (xs : Array Int) := mkAppN (mkConst n) (xs.map fun i => mkNatLit i.toNat)
def cycle (xs : Array Int) := appNat ``CycleLabels.mk (xs.extract 0 5)

private def atomExpr (row : Array Int) : Except String Expr := do
  match row.toList with
  | [1,a,b,c] => return appNat ``SignatureAtom.sign #[a,b,c]
  | [2,a,b] => return appNat ``SignatureAtom.triangle #[a,b,0,0]
  | [2,p,a,b,c] => return appNat ``SignatureAtom.triangle #[p,a,b,c]
  | [3,a,b,c,d,e,p] => return mkApp2 (mkConst ``SignatureAtom.inside) (cycle #[a,b,c,d,e]) (mkNatLit p.toNat)
  | [4,c,u,v] => return appNat ``SignatureAtom.cone #[c,u,v]
  | [5,c,u,v] => return appNat ``SignatureAtom.sector #[c,u,v]
  | [6,c,u,v,x,y,z] => return appNat ``SignatureAtom.triple #[c,u,v,x,y,z]
  | _ => throw s!"unknown geometric atom {row}"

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

/-- Semantic interpretation and local, kernel-checked clause registration
for a family of geometric configurations. -/
structure Problem where
  context : Expr
  holds : Expr → Expr → Expr
  register : Expr → Expr → Expr → Expr

private def replay (pre : Name) (problem : Problem) (first limit : Nat) (atoms : Array Expr)
    (rules : Std.HashMap Nat Expr) (rows : Array Row) : CoreM Unit := do
  let ctx := var 0
  let ctxType := problem.context
  let atomName := fun (i : Nat) => (pre ++ `Atoms).str ("a" ++ toString i)
  if first == 0 then
    for i in [:atoms.size] do
      addDecl (.defnDecl {name := atomName i,levelParams := [],type := arrow ctxType (mkSort .zero),value := lamVar ctx ctxType (problem.holds ctx atoms[i]!),hints := .regular 1,safety := .safe})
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
      pure (problem.register ctx rule lits)
    else unitProof refs prop row
    addProof name (forallVar ctx ctxType ty) (lamVar ctx ctxType proof)
    refs := refs.insert row.id (row.lits,mkApp (mkConst name) ctx)
  if limit < rows.size then return ()
  let last := rows.back!
  if !last.lits.isEmpty then throwError "last clause is nonempty"
  let unsat := pre ++ .str .anonymous ("r" ++ toString last.id)
  addProof (pre ++ `refute) (arrow ctxType (mkConst ``False)) (mkConst unsat)

/-- Reconstruct the implication proof at each row, then emit the empty
clause as a theorem denying the geometric counterexample. -/
def check (pre : Name) (problem : Problem) (first limit : Nat) (path : System.FilePath)
    (readRule : Array Int → Except String Expr) : CommandElabM Unit := do
  let data ← SignatureTrace.read path
  let atoms ← ofExcept <| data.atoms.mapM atomExpr
  let mut rules : Std.HashMap Nat Expr := {}
  for item in data.rules do
    rules := rules.insert item[0]!.toNat (← ofExcept <| readRule (item.extract 1 item.size))
  let rows ← ofExcept <| data.rows.mapM parseRow
  liftCoreM (replay pre problem first limit (#[mkConst ``SignatureAtom.zero] ++ atoms) rules rows)

end ConvexHoles.SignatureRup
