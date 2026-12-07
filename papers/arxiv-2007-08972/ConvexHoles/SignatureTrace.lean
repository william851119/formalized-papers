import Lean

namespace ConvexHoles.SignatureTrace

/-- The binary file records the semantic variables, the rule number and
parameters for each original clause, and the signed literals and ordered
unit hints of each proof step. Integers are base-128 encoded. -/
structure Trace where
  atoms : Array (Array Int)
  rules : Array (Array Int)
  rows : Array (Array Int)

private structure Cursor where
  bytes : ByteArray
  pos : Nat := 0

private abbrev Parse := StateT Cursor (Except String)

private def byte : Parse Nat := do
  let s ← get
  if h : s.pos < s.bytes.size then
    set {s with pos := s.pos+1}
    return s.bytes[s.pos].toNat
  else throw "unexpected end of signature proof"

private partial def natural : Parse Nat := do
  let mut shift := 1
  let mut result := 0
  repeat
    let b ← byte
    result := result+(b%128)*shift
    if b<128 then return result
    shift := shift*128
  return result

private def signed : Parse Int := do
  let value ← natural
  return if value%2=0 then (value/2 : Nat) else -((value/2 : Nat) : Int)-1

private def naturalRows (deltaFirst : Bool) : Parse (Array (Array Int)) := do
  let mut out := #[]
  let mut previous := 0
  let count ← natural
  for _ in [:count] do
    let len ← natural
    let mut xs := #[]
    for j in [:len] do
      let x ← natural
      if deltaFirst && j=0 then
        previous := previous+x
        xs := xs.push (Int.ofNat previous)
      else xs := xs.push (Int.ofNat x)
    out := out.push xs
  return out

private def proofRows : Parse (Array (Array Int)) := do
  let mut rows := #[]
  let mut id := 0
  let count ← natural
  for _ in [:count] do
    id := id+(← natural)
    let mut row := #[Int.ofNat id]
    let count ← natural
    for _ in [:count] do row := row.push (← signed)
    row := row.push 0
    let mut last := Int.ofNat id
    let count ← natural
    for _ in [:count] do
      last := last+(← signed)
      row := row.push last
    rows := rows.push (row.push 0)
  return rows

private def parse : Parse Trace := do
  for b in #[67,72,80,50] do
    if (← byte) != b then throw "invalid signature proof header"
  let atoms ← naturalRows false
  let rules ← naturalRows true
  let rows ← proofRows
  let s ← get
  if s.pos != s.bytes.size then throw "extra signature proof data"
  return ⟨atoms,rules,rows⟩

def read (path : System.FilePath) : IO Trace := do
  let bytes ← IO.FS.readBinFile path
  IO.ofExcept (parse.run' ⟨bytes,0⟩)

end ConvexHoles.SignatureTrace
