import ConvexHoles.SignatureClauses

namespace ConvexHoles
open scoped Classical
noncomputable section

/-- An ordered candidate cycle, before checking that its vertices are distinct. -/
structure CycleLabels where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  deriving DecidableEq

def CycleLabels.get (w : CycleLabels) : Fin 5 → ℕ := ![w.a,w.b,w.c,w.d,w.e]

/-- Variables of the finite encoding. All indices retain their mathematical
meaning, including the five specific vertices of each candidate pentagon. -/
inductive SignatureAtom where
  | zero
  | sign (a b c : ℕ)
  | triangle (p a b c : ℕ)
  | inside (w : CycleLabels) (p : ℕ)
  | cone (c u v : ℕ)
  | sector (c u v : ℕ)
  | triple (c u v x y z : ℕ)
  deriving DecidableEq

namespace SignatureObstruction
variable {l r : ℕ} (S : SignatureObstruction l r)

def raw (a b c : ℕ) : Bool :=
  if ha : a<l+r then if hb : b<l+r then if hc : c<l+r then
    S.sign ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ else false else false else false

@[simp] theorem raw_val (a b c : Fin (l+r)) : S.raw a.val b.val c.val = S.sign a b c := by
  simp [raw]

@[simp] theorem extended_val (a b c : Fin (l+r)) :
    extendSigns S.raw a.val b.val c.val = extendSigns S.sign a b c := by
  simp only [extendSigns,Fin.val_inj,raw_val,← Fin.lt_def]

def atom (oneSector : Bool) : SignatureAtom → Prop
  | .zero => False
  | .sign a b c => S.raw a b c = true
  | .triangle p a b c => InTriangleCertificate (extendSigns S.raw) p a b c
  | .inside w p => ∀ i : Fin 5, extendSigns S.raw (w.get i) (w.get (i+1)) p = true
  | .cone c u v => ∃ a b d : Fin (l+r), a.val=c ∧ b.val=u ∧ d.val=v ∧ S.ClosedCone a b d
  | .sector c u v => ∃ a b d : Fin (l+r), a.val=c ∧ b.val=u ∧ d.val=v ∧ S.SelectedSector oneSector a b d
  | .triple c u v x y z => (∃ a b d : Fin (l+r), a.val=c ∧ b.val=u ∧ d.val=v ∧ S.SelectedSector oneSector a b d) ∧
      InSector (extendSigns S.raw) c u v x ∧
      InSector (extendSigns S.raw) c u v y ∧ InSector (extendSigns S.raw) c u v z


end SignatureObstruction

structure SignatureLiteral where
  atom : SignatureAtom
  positive : Bool
  deriving DecidableEq

namespace SignatureLiteral
def flip (x : SignatureLiteral) : SignatureLiteral := ⟨x.atom,!x.positive⟩
def Holds (ν : SignatureAtom → Prop) (x : SignatureLiteral) : Prop :=
  if x.positive then ν x.atom else ¬ν x.atom

@[simp] theorem holds_flip (ν : SignatureAtom → Prop) (x : SignatureLiteral) :
    x.flip.Holds ν ↔ ¬x.Holds ν := by
  rcases x with ⟨a,b⟩
  cases b <;> simp [Holds,flip]

def directed (a b c : ℕ) : SignatureLiteral :=
  if a=b ∨ b=c ∨ a=c then ⟨.zero,true⟩
  else if a<b then
    if b<c then ⟨.sign a b c,true⟩ else if a<c then ⟨.sign a c b,false⟩ else ⟨.sign c a b,true⟩
  else if a<c then ⟨.sign b a c,false⟩ else if b<c then ⟨.sign b c a,true⟩ else ⟨.sign c b a,false⟩

@[simp] theorem holds_directed {l r} (S : SignatureObstruction l r) (mode : Bool) (a b c : ℕ) :
    (directed a b c).Holds (S.atom mode) ↔ extendSigns S.raw a b c = true := by
  unfold directed extendSigns
  split_ifs <;> simp [Holds,SignatureObstruction.atom]

end SignatureLiteral

def ValidSignatureClause (ν : SignatureAtom → Prop) (xs : List SignatureLiteral) : Prop :=
  ∃ x ∈ xs, x.Holds ν

def ContradictSignatureClause (ν : SignatureAtom → Prop) : List SignatureLiteral → Prop
  | [] => False
  | x::xs => (if x.positive then ¬ν x.atom else ν x.atom) → ContradictSignatureClause ν xs

theorem contradict_signature_clause (ν : SignatureAtom → Prop) {xs ys : List SignatureLiteral}
    (sub : xs.all (fun x => ys.contains x) = true) (h : ValidSignatureClause ν xs) : ContradictSignatureClause ν ys := by
  obtain ⟨x,hx,ok⟩ := h
  have mem : x ∈ ys := by simpa using List.all_eq_true.mp sub x hx
  clear sub hx xs
  induction ys with
  | nil => simp at mem
  | cons a t ih =>
    intro neg
    rcases List.mem_cons.mp mem with rfl|rest
    · rcases x with ⟨y,b⟩
      cases b <;> simp_all [SignatureLiteral.Holds]
    · exact ih rest

end
end ConvexHoles
