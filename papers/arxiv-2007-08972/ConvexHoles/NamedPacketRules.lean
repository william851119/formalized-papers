import ConvexHoles.NamedSignRules

namespace ConvexHoles.NamedPlane
open SignatureLiteral
open scoped Classical
noncomputable section
variable {n : ℕ} [NeZero n] (P : NamedPlane n)
local notation "valid" => ValidSignatureClause P.eval

def orderRule (a b c : ℕ) : List SignatureLiteral :=
  [(before a b).flip,(before b c).flip,before a c]

theorem orderRule_valid {a b c : ℕ} (ha : a<n) (hb : b<n) (hc : c<n) : valid (orderRule a b c) := by
  by_contra none
  have bad x (hx : x∈orderRule a b c) : ¬x.Holds P.eval := fun ok => none ⟨x,hx,ok⟩
  have ab := bad _ (show (before a b).flip∈orderRule a b c by simp [orderRule])
  have bc := bad _ (show (before b c).flip∈orderRule a b c by simp [orderRule])
  have ac := bad _ (show before a c∈orderRule a b c by simp [orderRule])
  simp only [holds_flip,not_not,P.holds_before ha hb,P.holds_before hb hc,P.holds_before ha hc] at *
  exact ac (ab.trans bc)

def forbid (t : SignatureLiteral) (positive : Bool) := if positive then t.flip else t

def orderedPacket (a b c d : ℕ) (w x y z : Bool) : List SignatureLiteral :=
  [(before a b).flip,(before b c).flip,(before c d).flip,
    forbid (directed a b c) w,forbid (directed a b d) x,
    forbid (directed a c d) y,forbid (directed b c d) z]

theorem orderedPacket_valid {a b c d : ℕ} (ha : a<n) (hb : b<n) (hc : c<n) (hd : d<n)
    {w x y z : Bool} (excluded : ¬PacketAllowed w x y z) : valid (orderedPacket a b c d w x y z) := by
  by_contra none
  have bad l (h : l∈orderedPacket a b c d w x y z) : ¬l.Holds P.eval := fun ok => none ⟨l,h,ok⟩
  have ab := bad _ (show (before a b).flip∈_ by simp [orderedPacket])
  have bc := bad _ (show (before b c).flip∈_ by simp [orderedPacket])
  have cd := bad _ (show (before c d).flip∈_ by simp [orderedPacket])
  simp only [holds_flip,not_not,P.holds_before ha hb,P.holds_before hb hc,P.holds_before hc hd] at ab bc cd
  have truth {i j k : ℕ} (hi : i<n) (hj : j<n) (hk : k<n) (f : Bool)
      (h : ¬(forbid (directed i j k) f).Holds P.eval) : tripleSign (P.point i) (P.point j) (P.point k)=f := by
    cases f with
    | false => exact Bool.eq_false_iff.mpr (fun ok => h ((P.holds_turn hi hj hk).mpr ok))
    | true => exact (P.holds_turn hi hj hk).mp (not_not.mp (fun neg => h ((holds_flip ..).mpr neg)))
  have pack := signature_packet ab bc cd
  apply excluded
  rwa [truth ha hb hc w (bad _ (by simp [orderedPacket])),truth ha hb hd x (bad _ (by simp [orderedPacket])),
    truth ha hc hd y (bad _ (by simp [orderedPacket])),truth hb hc hd z (bad _ (by simp [orderedPacket]))] at pack

theorem named_edge_clause (w : CycleLabels) (p : ℕ) (i : Fin 5) (bd : ∀ j,w.get j<n) (pn : p<n) :
    valid [⟨.inside w p,false⟩,directed (w.get i) (w.get (i+1)) p] := by
  by_cases h : P.eval (.inside w p)
  · exact ⟨_,by simp,(P.holds_turn (bd _) (bd _) pn).mpr (h i)⟩
  · exact ⟨⟨.inside w p,false⟩,List.mem_cons_self,h⟩

/-- A blocked mixed cycle on the selected labels gives a clause with
one literal for each nonvertex that could lie inside the polygon. -/
theorem named_polygon_clause (w : CycleLabels) (bd : ∀i,w.get i<n) (inj : Function.Injective w.get)
    (obstructed : ¬FiveCycleCertificate (fun i j k : Fin n =>
      tripleSign (P.label i).val (P.label j).val (P.label k).val)
      ⟨fun i => ⟨w.get i,bd i⟩,fun _ _ eq => inj (congrArg Fin.val eq)⟩) :
    valid (SignatureObstruction.blockedClause n w) := by
  let e : Fin 5 ↪ Fin n := ⟨fun i => ⟨w.get i,bd i⟩,fun _ _ eq => inj (congrArg Fin.val eq)⟩
  by_contra none
  have bad l (h : l∈SignatureObstruction.blockedClause n w) : ¬l.Holds P.eval := fun ok => none ⟨l,h,ok⟩
  apply obstructed
  constructor
  · intro i j ji js
    have mem : directed (w.get i) (w.get (i+1)) (w.get j)∈SignatureObstruction.polygonSupports w := by
      refine List.mem_flatMap.mpr ⟨i,by simp,List.mem_filterMap.mpr ⟨j,by simp,?_⟩⟩
      simp [ji,js]
    have h := bad _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,mem,rfl⟩))
    rw [holds_flip,not_not,P.holds_turn (bd _) (bd _) (bd _)] at h
    change tripleSign (P.label (e i)).val (P.label (e (i+1))).val (P.label (e j)).val=true
    simpa only [←P.point_val,e,Function.Embedding.coeFn_mk] using h
  · intro p outside
    have mem : ⟨.inside w p.val,true⟩∈SignatureObstruction.polygonOutsiders n w := by
      apply List.mem_map.mpr
      refine ⟨p.val,List.mem_filter.mpr ⟨List.mem_range.mpr p.isLt,?_⟩,rfl⟩
      exact List.all_eq_true.mpr (fun i _ => bne_iff_ne.mpr (fun eq => outside i (Fin.ext eq)))
    have f := bad _ (List.mem_append_right _ mem)
    change ¬∀i : Fin 5,tripleSign (P.point (w.get i)) (P.point (w.get (i+1))) (P.point p.val)=true at f
    push_neg at f
    obtain ⟨i,h⟩ := f
    refine ⟨i,?_⟩
    change tripleSign (P.label (e i)).val (P.label (e (i+1))).val (P.label p).val=false
    simpa only [←P.point_val,e,Function.Embedding.coeFn_mk] using (Bool.eq_false_iff.mpr h)

end
end ConvexHoles.NamedPlane
