import ConvexHoles.NamedPacketRules

namespace ConvexHoles
open SignatureLiteral SignatureObstruction Finset
open scoped Classical
noncomputable section

abbrev WindowTriple := ℕ × ℕ × ℕ

/-- The apex and two successive angular intervals, followed by the two
occupants on each side of the middle ray. -/
def doubleTurns : List WindowTriple :=
  [(0,1,2),(0,2,3),(0,1,3),(0,1,4),(0,4,2),(0,1,5),(0,5,2),
    (0,2,6),(0,6,3),(0,2,7),(0,7,3)]

structure DoubleWindowCounter where
  points : NamedPlane 9
  separated : ∀a<4,∀b<9,4≤b → points.point a 0<points.point b 0
  turns : ∀t∈doubleTurns,tripleSign (points.point t.1) (points.point t.2.1) (points.point t.2.2)=true
  outside : ¬(tripleSign (points.point 0) (points.point 1) (points.point 8)=true ∧
    tripleSign (points.point 0) (points.point 8) (points.point 3)=true)
  noCycle : ∀w : Fin 5 ↪ Fin 9,(∃ i,(w i).val<4) → (∃ i,4≤(w i).val ∧ (w i).val<8) →
    ¬FiveCycleCertificate (fun a b c => tripleSign (points.label a).val
      (points.label b).val (points.label c).val) w

def DoubleWindowCounter.evaluate (C : DoubleWindowCounter) : SignatureAtom → Prop := C.points.eval

inductive DoubleWindowRule where
  | increasing (a b c : ℕ)
  | separation (a b : ℕ)
  | packet (a b c d : ℕ) (p q s t : Bool)
  | turn (index : ℕ)
  | outside
  | edge (w : CycleLabels) (p j : ℕ)
  | polygon (w : CycleLabels)

namespace DoubleWindowRule

def turnAt (k : ℕ) : WindowTriple := doubleTurns[k]?.getD (0,0,0)

def clause : DoubleWindowRule → List SignatureLiteral
  | .increasing a b c => NamedPlane.orderRule a b c
  | .separation a b => [NamedPlane.before a b]
  | .packet a b c d p q s t => NamedPlane.orderedPacket a b c d p q s t
  | .turn k => let (a,b,c) := turnAt k; [directed a b c]
  | .outside => [(directed 0 1 8).flip,(directed 0 8 3).flip]
  | .edge w p j => let i := Fin.ofNat 5 j; [⟨.inside w p,false⟩,directed (w.get i) (w.get (i+1)) p]
  | .polygon w => blockedClause 9 w

def eligible : DoubleWindowRule → Bool
  | .increasing a b c => a<9 && b<9 && c<9
  | .separation a b => a<4 && 4≤b && b<9
  | .packet a b c d p q s t => a<9 && b<9 && c<9 && d<9 &&
      !((p != s || q == p) && (p != t || (q == p && s == p)) && (q != t || s == q))
  | .turn k => k<11
  | .outside => true
  | .edge w p _ => p<9 && (List.finRange 5).all (fun i => w.get i<9)
  | .polygon w => let l := List.finRange 5
    l.all (fun i=>w.get i<9) && l.all (fun i=>l.all (fun j=>w.get i != w.get j || i == j)) &&
    l.any (fun i=>w.get i<4) && l.any (fun i=>4≤w.get i && w.get i<8)

theorem sound (C : DoubleWindowCounter) (rule : DoubleWindowRule) (ok : rule.eligible=true) :
    ValidSignatureClause C.points.eval rule.clause := by
  cases rule with
  | increasing a b c =>
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact C.points.orderRule_valid ok.1.1 ok.1.2 ok.2
  | separation a b =>
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨_,by simp [clause],(C.points.holds_before (by omega : a<9) ok.2).mpr
      (C.separated a ok.1.1 b ok.2 ok.1.2)⟩
  | packet a b c d p q s t =>
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
    apply C.points.orderedPacket_valid ok.1.1.1.1 ok.1.1.1.2 ok.1.1.2 ok.1.2
    cases p <;> cases q <;> cases s <;> cases t <;> simp_all [PacketAllowed]
  | turn k =>
    have range : k<11 := of_decide_eq_true ok
    let i : Fin 11 := ⟨k,range⟩
    have good (i : Fin 11) : turnAt i.val∈doubleTurns ∧ (turnAt i.val).1<9 ∧
        (turnAt i.val).2.1<9 ∧ (turnAt i.val).2.2<9 := by decide +revert
    obtain ⟨hit,a,b,c⟩ := good i
    exact ⟨_,by simp [clause,i],(C.points.holds_turn a b c).mpr (C.turns _ hit)⟩
  | outside =>
    by_contra none
    apply C.outside
    constructor
    · apply (C.points.holds_turn (a:=0) (b:=1) (c:=8) (by decide) (by decide) (by decide)).mp
      by_contra bad
      exact none ⟨_,by simp [clause],(holds_flip ..).mpr bad⟩
    · apply (C.points.holds_turn (a:=0) (b:=8) (c:=3) (by decide) (by decide) (by decide)).mp
      by_contra bad
      exact none ⟨_,by simp [clause],(holds_flip ..).mpr bad⟩
  | edge w p j =>
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,forall_true_left] at ok
    exact C.points.named_edge_clause w p _ ok.2 ok.1
  | polygon w =>
    simp only [eligible,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,List.mem_finRange,
      forall_true_left,true_and,decide_eq_true_eq,Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at ok
    have inj : Function.Injective w.get := fun i j eq => (ok.1.1.2 i j).resolve_left (not_not_intro eq)
    exact C.points.named_polygon_clause w ok.1.1.1 inj (C.noCycle _ ok.1.2 ok.2)

theorem register (C : DoubleWindowCounter) (rule : DoubleWindowRule) (ys : List SignatureLiteral)
    (ok : rule.eligible=true) (incl : rule.clause.all (fun x=>ys.contains x)=true) :
    ContradictSignatureClause C.points.eval ys := contradict_signature_clause _ incl (rule.sound C ok)

end DoubleWindowRule
end
end ConvexHoles
