import ConvexHoles.SignatureLiterals

namespace ConvexHoles
open SignatureLiteral
open scoped Classical
noncomputable section

namespace SignatureObstruction
variable {l r : ℕ} (S : SignatureObstruction l r) (mode : Bool)
local notation "valid" => ValidSignatureClause (S.atom mode)

theorem raw_packet {a b c d : ℕ} (ab : a < b) (bc : b < c) (cd : c < d) (dn : d < l+r) :
    PacketAllowed (S.raw a b c) (S.raw a b d) (S.raw a c d) (S.raw b c d) := by
  let i : Fin (l+r) := ⟨a,by omega⟩
  let j : Fin (l+r) := ⟨b,by omega⟩
  let k : Fin (l+r) := ⟨c,by omega⟩
  let m : Fin (l+r) := ⟨d,dn⟩
  simpa only [← S.raw_val] using S.packets i j k m ab bc cd

def packetClause (a b c d : ℕ) (p q s t : Bool) : List SignatureLiteral :=
  [⟨.sign a b c,!p⟩,⟨.sign a b d,!q⟩,⟨.sign a c d,!s⟩,⟨.sign b c d,!t⟩]

theorem packet_clause {a b c d : ℕ} (ab : a < b) (bc : b < c) (cd : c < d) (dn : d < l+r)
    {p q s t : Bool} (forbidden : ¬PacketAllowed p q s t) : valid (packetClause a b c d p q s t) := by
  have pack := S.raw_packet ab bc cd dn
  by_contra neg
  simp only [packetClause,ValidSignatureClause,List.mem_cons,List.not_mem_nil,or_false,
    exists_eq_or_imp,not_or] at neg
  simp only [exists_eq_left] at neg
  have equal (a b : Bool) (h : ¬(if (!b) = true then a = true else ¬a = true)) : a = b := by
    cases a <;> cases b <;> simp_all
  apply forbidden
  rwa [← equal (S.raw a b c) p neg.1,← equal (S.raw a b d) q neg.2.1,
    ← equal (S.raw a c d) s neg.2.2.1,← equal (S.raw b c d) t neg.2.2.2]

def triangleSides (p a b c : ℕ) : List SignatureLiteral :=
  [directed a b c,directed a b p,directed b c p,directed c a p]

theorem triangle_clause (p a b c : ℕ) (k : Fin 4) :
    valid [⟨.triangle p a b c,false⟩,(triangleSides p a b c)[k.val]'(by simp [triangleSides])] := by
  by_cases h : S.atom mode (.triangle p a b c)
  · refine ⟨(triangleSides p a b c)[k.val]'(by simp [triangleSides]),by simp,?_⟩
    change InTriangleCertificate (extendSigns S.raw) p a b c at h
    fin_cases k <;> simp only [triangleSides,List.getElem_cons_zero,List.getElem_cons_succ,holds_directed]
    exacts [h.1,h.2.1,h.2.2.1,h.2.2.2]
  · exact ⟨_,List.mem_cons_self,h⟩

theorem convex_triangle_clause (cv : ¬LeftTriangleWitness (l:=l) (r:=r) (extendSigns S.sign))
    (p a b c : Fin (l+r)) (pl : p.val<l) (al : a.val<l) (bl : b.val<l) (cl : c.val<l) :
    valid ((triangleSides p.val a.val b.val c.val).map flip) := by
  by_contra none
  apply cv
  refine ⟨p,a,b,c,pl,al,bl,cl,?_⟩
  simp only [ValidSignatureClause,List.mem_map,exists_exists_and_eq_and,holds_flip,
    not_exists,not_and,not_not] at none
  have side (x) (hx : x∈triangleSides p.val a.val b.val c.val) := none x hx
  unfold InTriangleCertificate
  simpa only [holds_directed,extended_val] using
    (show _ ∧ _ ∧ _ ∧ _ from ⟨side (directed a.val b.val c.val) (by simp [triangleSides]),
      side (directed a.val b.val p.val) (by simp [triangleSides]),
      side (directed b.val c.val p.val) (by simp [triangleSides]),
      side (directed c.val a.val p.val) (by simp [triangleSides])⟩)

theorem polygon_edge_clause (w : CycleLabels) (p : ℕ) (i : Fin 5) :
    valid [⟨.inside w p,false⟩, directed (w.get i) (w.get (i+1)) p] := by
  by_cases h : S.atom mode (.inside w p)
  · exact ⟨_,by simp,(holds_directed ..).mpr (h i)⟩
  · exact ⟨_,List.mem_cons_self,h⟩

def polygonSupports (w : CycleLabels) : List SignatureLiteral :=
  (List.finRange 5).flatMap fun i => (List.finRange 5).filterMap fun j =>
    if j=i ∨ j=i+1 then none else some (directed (w.get i) (w.get (i+1)) (w.get j))

def polygonOutsiders (n : ℕ) (w : CycleLabels) : List SignatureLiteral :=
  ((List.range n).filter fun p => (List.finRange 5).all fun i => p != w.get i).map
    fun p => ⟨.inside w p,true⟩

def blockedClause (n : ℕ) (w : CycleLabels) : List SignatureLiteral :=
  (polygonSupports w).map flip ++ polygonOutsiders n w

theorem polygon_block_clause (w : CycleLabels) (bd : ∀ i, w.get i < l+r)
    (inj : Function.Injective w.get) (left : ∃ i, w.get i < l) (right : ∃ j, l ≤ w.get j) :
    valid (blockedClause (l+r) w) := by
  by_contra allFalse
  have fail (x) (hx : x ∈ blockedClause (l+r) w) : ¬x.Holds (S.atom mode) :=
    fun h => allFalse ⟨x,hx,h⟩
  let v : Fin 5 ↪ Fin (l+r) := ⟨fun i => ⟨w.get i,bd i⟩,fun i j eq => inj (congrArg Fin.val eq)⟩
  obtain ⟨p,outside,inside⟩ := S.blocked_polygon v ⟨left,right⟩ (by
    intro i j ji jn
    have mem : directed (w.get i) (w.get (i+1)) (w.get j) ∈ polygonSupports w := by
      refine List.mem_flatMap.mpr ⟨i,by simp,List.mem_filterMap.mpr ⟨j,by simp,?_⟩⟩
      simp [ji,jn]
    have f := fail _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,mem,rfl⟩))
    rw [holds_flip,not_not,holds_directed] at f
    exact (S.extended_val (v i) (v (i+1)) (v j)).symm ▸ f)
  apply fail ⟨.inside w p.val,true⟩
  · apply List.mem_append_right
    refine List.mem_map.mpr ⟨p.val,List.mem_filter.mpr ⟨List.mem_range.mpr p.isLt,?_⟩,rfl⟩
    apply List.all_eq_true.mpr
    intro i _
    exact bne_iff_ne.mpr (fun eq => outside i (Fin.ext eq))
  · change ∀ i : Fin 5,extendSigns S.raw (w.get i) (w.get (i+1)) p.val=true
    intro i
    exact (S.extended_val (v i) (v (i+1)) p).trans (inside i)

end SignatureObstruction
end
end ConvexHoles
