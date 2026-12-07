import ConvexHoles.NamedPacketRules

namespace ConvexHoles
open SignatureLiteral SignatureObstruction
open scoped Classical
noncomputable section

namespace ReflexWindow

def turns : List (ℕ×ℕ×ℕ) :=
  [(0,1,2),(0,2,3),(0,3,1),(0,3,8),(0,8,1),(0,1,4),(0,4,2),
    (0,1,5),(0,5,2),(0,2,6),(0,6,3),(0,2,7),(0,7,3)]

def core (n : ℕ) : Bool := 4≤n && n<8

def candidates : List (ℕ×ℕ×ℕ) :=
  (0,0,0)::([4,5,6,7].flatMap fun p=>[4,5,6,7].flatMap fun u=>[4,5,6,7].filterMap fun v=>
    if p=u ∨ p=v ∨ u=v then none else some (p,u,v))

def marker (p u v : ℕ) : SignatureLiteral := ⟨.cone p u v,true⟩

def turn (P : NamedPlane 9) (a b c : ℕ) := tripleSign (P.point a) (P.point b) (P.point c)

def lower (h : Bool) : ℕ := if h then 0 else 3
def upper (h : Bool) : ℕ := if h then 1 else 0

def guards (w : CycleLabels) (k : Fin 5) (h : Bool) :=
  (List.finRange 5).filterMap fun i=>
    if i=k ∨ w.get i=lower h ∨ w.get i=upper h then none else some (directed (lower h) (upper h) (w.get i))

def MarkedCases (P : NamedPlane 9) : Prop :=
  (∃t∈candidates,P.marked t.1 t.2.1 t.2.2) ∧
  (P.marked 0 0 0 → ∀p a b c,core p=true → core a=true → core b=true → core c=true →
    ¬InTriangleCertificate (turn P) p a b c) ∧
  (∀p u v,P.marked p u v → (p,u,v)≠(0,0,0) →
    turn P p u v=true ∧
    (∀b,4≤b → b<9 → b≠p → b≠u → b≠v → InTriangleCertificate (turn P) p u v b) ∧
    ∀a<4,¬(turn P p u a=true ∧ turn P p a v=true))

structure Counter where
  points : NamedPlane 9
  separation : ∀a<4,∀b<9,4≤b → points.point a 0<points.point b 0
  direction : points.point 0 0 < points.point 2 0
  shape : ∀t∈turns,turn points t.1 t.2.1 t.2.2=true
  choices : MarkedCases points
  blocked : ∀(w : Fin 5 ↪ Fin 9) (k : Fin 5) (h : Bool),
    (∃i,i≠k ∧ (w i).val<4) → (∃i,i≠k ∧ 4 ≤ (w i).val) →
    (∀i,i≠k → (w i).val≠lower h → (w i).val≠upper h → turn points (lower h) (upper h) (w i).val=true) →
    ¬FiveCycleCertificate (fun a b c=>tripleSign (points.label a).val (points.label b).val (points.label c).val) w

def Counter.evaluate (C : Counter) (a : SignatureAtom) := C.points.eval a

theorem valid_guarded {ν : SignatureAtom→Prop} (L R : List SignatureLiteral)
    (hyp : (∀l∈L,l.Holds ν) → ValidSignatureClause ν R) :
    ValidSignatureClause ν (L.map flip ++ R) := by
  by_cases all : ∀l∈L,l.Holds ν
  · obtain ⟨r,hr,tr⟩ := hyp all
    exact ⟨r,List.mem_append_right _ hr,tr⟩
  · push_neg at all
    obtain ⟨l,hl,fail⟩ := all
    exact ⟨l.flip,List.mem_append_left _ (List.mem_map.mpr ⟨l,hl,rfl⟩),(holds_flip ..).mpr fail⟩

theorem holds_triangle (P : NamedPlane 9) {p a b c : ℕ}
    (hp : p<9) (ha : a<9) (hb : b<9) (hc : c<9) :
    (∀l∈triangleSides p a b c,l.Holds P.eval) ↔ InTriangleCertificate (turn P) p a b c := by
  simp only [triangleSides,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
    P.holds_turn ha hb hc,P.holds_turn ha hb hp,P.holds_turn hb hc hp,P.holds_turn hc ha hp]
  rfl

theorem guard_polygon (C : Counter) (w : CycleLabels) (k : Fin 5) (h : Bool)
    (bd : ∀i,w.get i<9) (inj : Function.Injective w.get)
    (left : ∃i,i≠k ∧ w.get i<4) (right : ∃i,i≠k ∧ 4≤w.get i) :
    ValidSignatureClause C.points.eval ((guards w k h).map flip ++ blockedClause 9 w) := by
  apply valid_guarded
  intro ok
  apply C.points.named_polygon_clause w bd inj
  apply C.blocked _ k h left right
  intro i ik ia ib
  change w.get i≠lower h at ia
  change w.get i≠upper h at ib
  have small : lower h<9 ∧ upper h<9 := by cases h <;> decide
  apply (C.points.holds_turn small.1 small.2 (bd i)).mp
  apply ok
  exact List.mem_filterMap.mpr ⟨i,by simp,by simp [ik,ia,ib]⟩

end ReflexWindow
end
end ConvexHoles
