import ConvexHoles.ReflexWindowTypes

namespace ConvexHoles.ReflexWindow
open SignatureLiteral SignatureObstruction
open scoped Classical
noncomputable section

inductive Rule where
  | increasing (a b c : ℕ)
  | separation (a b : ℕ)
  | direction (a b : ℕ)
  | packet (a b c d : ℕ) (p q s t : Bool)
  | shape (index : ℕ)
  | edge (w : CycleLabels) (p i : ℕ)
  | polygon (w : CycleLabels) (k : ℕ) (h : Bool)
  | convex (p a b c : ℕ)
  | oriented (p u v : ℕ)
  | triangle (p u v b j : ℕ)
  | empty (p u v a : ℕ)
  | choice

namespace Rule

def turnAt (k : ℕ) := turns[k]?.getD (0,0,0)
def triAt (p a b c j : ℕ) := (triangleSides p a b c)[Fin.ofNat 4 j |>.val]'(by simpa only [triangleSides,List.length_cons,List.length_nil] using (Fin.ofNat 4 j).isLt)
def eligible : Rule → Bool
  | .increasing a b c => a<9 && b<9 && c<9
  | .separation a b => a<4 && 4≤b && b<9
  | .direction a b => a==0 && b==2
  | .packet a b c d p q s t => a<9 && b<9 && c<9 && d<9 &&
      !((p != s || q == p) && (p != t || (q == p && s == p)) && (q != t || s == q))
  | .shape k => k<13
  | .edge w p _ => p<9 && (List.finRange 5).all (fun i => w.get i<9)
  | .polygon w k _ => let l := List.finRange 5; let exc := Fin.ofNat 5 k
    l.all (fun i=>w.get i<9) && l.all (fun i=>l.all (fun j=>w.get i != w.get j || i == j)) &&
    l.any (fun i=>i != exc && w.get i<4) && l.any (fun i=>i != exc && 4≤w.get i)
  | .convex p a b c => core p && core a && core b && core c
  | .oriented p u v => core p && core u && core v
  | .triangle p u v b _ => core p && core u && core v && 4≤b && b<9 && b != p && b != u && b != v
  | .empty p u v a => core p && core u && core v && a<4
  | .choice => true

def clause : Rule → List SignatureLiteral
  | .increasing a b c => NamedPlane.orderRule a b c
  | .separation a b | .direction a b => [NamedPlane.before a b]
  | .packet a b c d p q s t => NamedPlane.orderedPacket a b c d p q s t
  | .shape k => let t := turnAt k; [directed t.1 t.2.1 t.2.2]
  | .edge w p j => let i := Fin.ofNat 5 j; [⟨.inside w p,false⟩,directed (w.get i) (w.get (i+1)) p]
  | .polygon w k h => (guards w (Fin.ofNat 5 k) h).map flip ++ blockedClause 9 w
  | .convex p a b c => (marker 0 0 0 :: triangleSides p a b c).map flip
  | .oriented p u v => [(marker p u v).flip,directed p u v]
  | .triangle p u v b j => [(marker p u v).flip,triAt p u v b j]
  | .empty p u v a => [marker p u v,directed p u a,directed p a v].map flip
  | .choice => candidates.map fun t=>marker t.1 t.2.1 t.2.2

private theorem range_of_core {t} (h : core t=true) : t<9 := by
  simp [core] at h
  omega

private theorem not_base {p u v : ℕ} (hp : core p=true) : (p,u,v)≠(0,0,0) := by
  rintro e
  have eq : p=0 := congrArg Prod.fst e
  simp [eq,core] at hp

theorem sound (C : Counter) (r : Rule) (ok : r.eligible=true) :
    ValidSignatureClause C.points.eval r.clause := by
  cases r with
  | increasing a b c =>
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact C.points.orderRule_valid ok.1.1 ok.1.2 ok.2
  | separation a b =>
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨_,by simp [clause],(C.points.holds_before (by omega : a<9) ok.2).mpr
      (C.separation a ok.1.1 b ok.2 ok.1.2)⟩
  | direction a b =>
    obtain ⟨rfl,rfl⟩ : a=0 ∧ b=2 := by simpa [eligible] using ok
    exact ⟨_,by simp [clause],(C.points.holds_before (by decide : 0<9) (by decide : 2<9)).mpr C.direction⟩
  | packet a b c d p q s t =>
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
    apply C.points.orderedPacket_valid ok.1.1.1.1 ok.1.1.1.2 ok.1.1.2 ok.1.2
    cases p <;> cases q <;> cases s <;> cases t <;> simp_all [PacketAllowed]
  | shape k =>
    let i : Fin 13 := ⟨k,of_decide_eq_true ok⟩
    have good (i : Fin 13) : turnAt i.val∈turns ∧ (turnAt i.val).1<9 ∧
        (turnAt i.val).2.1<9 ∧ (turnAt i.val).2.2<9 := by decide +revert
    obtain ⟨hit,a,b,c⟩ := good i
    exact ⟨_,by simp [clause,i],(C.points.holds_turn a b c).mpr (C.shape _ hit)⟩
  | edge w p j =>
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,forall_true_left] at ok
    exact C.points.named_edge_clause w p _ ok.2 ok.1
  | polygon w k h =>
    simp only [eligible,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,List.mem_finRange,
      forall_true_left,true_and,decide_eq_true_eq,Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at ok
    have inj : Function.Injective w.get := fun i j eq => (ok.1.1.2 i j).resolve_left (not_not_intro eq)
    exact guard_polygon C w _ h ok.1.1.1 inj ok.1.2 ok.2
  | convex p a b c =>
    simp only [eligible,Bool.and_eq_true] at ok
    change ValidSignatureClause _ (((marker 0 0 0 :: triangleSides p a b c).map flip) ++ [])
    apply valid_guarded
    intro holds
    apply False.elim
    apply C.choices.2.1 (holds _ List.mem_cons_self) p a b c ok.1.1.1 ok.1.1.2 ok.1.2 ok.2
    apply (holds_triangle C.points (range_of_core ok.1.1.1) (range_of_core ok.1.1.2)
      (range_of_core ok.1.2) (range_of_core ok.2)).mp
    exact fun l hl=>holds l (List.mem_cons_of_mem _ hl)
  | oriented p u v =>
    simp only [eligible,Bool.and_eq_true] at ok
    apply valid_guarded (L:=[marker p u v])
    intro h
    exact ⟨_,by simp,(C.points.holds_turn (range_of_core ok.1.1) (range_of_core ok.1.2) (range_of_core ok.2)).mpr
      (C.choices.2.2 p u v (h _ List.mem_cons_self) (not_base ok.1.1)).1⟩
  | triangle p u v b j =>
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨pc,uc⟩,vc⟩,lo⟩,hi⟩,bp⟩,bu⟩,bv⟩ := ok
    apply valid_guarded (L:=[marker p u v])
    intro h
    have tri := (C.choices.2.2 p u v (h _ List.mem_cons_self) (not_base pc)).2.1 b lo hi bp bu bv
    apply Exists.intro (triAt p u v b j)
    refine ⟨by simp, (holds_triangle C.points (range_of_core pc) (range_of_core uc) (range_of_core vc) hi).mpr tri _ ?_⟩
    exact List.getElem_mem ..
  | empty p u v a =>
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨pc,uc⟩,vc⟩,low⟩ := ok
    change ValidSignatureClause _ (([marker p u v,directed p u a,directed p a v].map flip) ++ [])
    apply valid_guarded
    intro h
    apply False.elim
    apply (C.choices.2.2 p u v (h _ List.mem_cons_self) (not_base pc)).2.2 a low
    exact ⟨(C.points.holds_turn (range_of_core pc) (range_of_core uc) (by omega)).mp (h _ (by simp)),
      (C.points.holds_turn (range_of_core pc) (by omega) (range_of_core vc)).mp (h _ (by simp))⟩
  | choice =>
    obtain ⟨t,ht,mark⟩ := C.choices.1
    exact ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,mark⟩

theorem register (C : Counter) (rule : Rule) (ys : List SignatureLiteral)
    (ok : rule.eligible=true) (incl : rule.clause.all (fun x=>ys.contains x)=true) :
    ContradictSignatureClause C.points.eval ys := contradict_signature_clause _ incl (rule.sound C ok)

end Rule
end
end ConvexHoles.ReflexWindow
