import ConvexHoles.SignatureRuleCheck

namespace ConvexHoles
open SignatureLiteral SignatureObstruction
open scoped Classical
noncomputable section

structure WedgeCounterexample (l r : ℕ) (convexLeft oneSector : Bool) where
  table : SignatureObstruction l r
  convex : convexLeft = true → ¬ LeftTriangleWitness (l:=l) (r:=r) (extendSigns table.sign)
  offending : ∃ c u v, table.SelectedSector oneSector c u v ∧
    ThreeInSector (l:=l) (r:=r) (extendSigns table.sign) c u v

namespace SignatureObstruction
variable {l r : ℕ} (S : SignatureObstruction l r) (mode : Bool)
local notation "valid" => ValidSignatureClause (S.atom mode)

private theorem imp_clause (a : SignatureAtom) (x : SignatureLiteral)
    (h : S.atom mode a → x.Holds (S.atom mode)) : valid [⟨a,false⟩,x] := by
  by_cases ok : S.atom mode a
  · exact ⟨x,by simp,h ok⟩
  · exact ⟨_,List.mem_cons_self,ok⟩

theorem cone_orientation_clause (c u v : ℕ) : valid [⟨.cone c u v,false⟩,directed c u v] := by
  apply S.imp_clause
  rintro ⟨a,b,d,rfl,rfl,rfl,h⟩
  exact (holds_directed ..).mpr ((S.extended_val a b d).trans h.2.2.2.1)

def wedgeSide (c u v p : ℕ) (last : Bool) : SignatureLiteral :=
  if last then directed c p v else directed c u p

theorem cone_side_clause (c u v p : ℕ) (last : Bool) (pn : p<l+r) (pc : p≠c) (pu : p≠u) (pv : p≠v) :
    valid [⟨.cone c u v,false⟩,wedgeSide c u v p last] := by
  apply S.imp_clause
  rintro ⟨a,b,d,rfl,rfl,rfl,h⟩
  let i : Fin (l+r) := ⟨p,pn⟩
  have actual := h.2.2.2.2 i (fun e => pc (congrArg Fin.val e)) (fun e => pu (congrArg Fin.val e))
    (fun e => pv (congrArg Fin.val e))
  cases last
  · exact (holds_directed ..).mpr ((S.extended_val a b i).trans actual.1)
  · exact (holds_directed ..).mpr ((S.extended_val a i d).trans actual.2)

theorem sector_orientation_clause (c u v : ℕ) : valid [⟨.sector c u v,false⟩,directed c u v] := by
  apply S.imp_clause
  rintro ⟨a,b,d,rfl,rfl,rfl,h⟩
  exact (holds_directed ..).mpr ((S.extended_val a b d).trans h.1.2.2.2.1)

theorem sector_empty_clause (c u v p : ℕ) (pl : p<l) (pc : p≠c) (pu : p≠u) (pv : p≠v) :
    valid [⟨.sector c u v,false⟩,(directed c u p).flip,(directed c p v).flip] := by
  by_cases hit : S.atom mode (.sector c u v)
  · obtain ⟨a,b,d,rfl,rfl,rfl,h⟩ := hit
    let i : Fin (l+r) := ⟨p,by omega⟩
    have empty := h.1.2.2.2.2 i pl (fun e => pc (congrArg Fin.val e)) (fun e => pu (congrArg Fin.val e))
      (fun e => pv (congrArg Fin.val e))
    by_cases first : (directed a.val b.val p).Holds (S.atom mode)
    · refine ⟨(directed a.val p d.val).flip,by simp,(holds_flip ..).mpr ?_⟩
      intro second
      exact empty ⟨(S.extended_val a b i).symm.trans ((holds_directed ..).mp first),
        (S.extended_val a i d).symm.trans ((holds_directed ..).mp second)⟩
    · exact ⟨(directed a.val b.val p).flip,by simp,(holds_flip ..).mpr first⟩
  · exact ⟨_,List.mem_cons_self,hit⟩

def coneChoices (l c : ℕ) : List SignatureLiteral :=
  (List.range l).flatMap fun u => (List.range l).filterMap fun v =>
    if c ≠ u ∧ c ≠ v ∧ u ≠ v then some ⟨.cone c u v,true⟩ else none

private theorem ne_of_oriented {n : ℕ} {σ : Fin n → Fin n → Fin n → Bool} {a b c : Fin n}
    (ori : extendSigns σ a b c = true) : a.val ≠ b.val ∧ a.val ≠ c.val ∧ b.val ≠ c.val := by
  unfold extendSigns at ori
  split at ori
  · contradiction
  · rename_i ne
    simpa [Fin.val_inj,not_or,and_assoc,and_left_comm,and_comm] using ne

theorem sector_cone_choices (c u v : ℕ) :
    ValidSignatureClause (S.atom true) (⟨.sector c u v,false⟩ :: coneChoices l c) := by
  by_cases hit : S.atom true (.sector c u v)
  · obtain ⟨a,b,d,rfl,rfl,rfl,h⟩ := hit
    obtain ⟨i,j,cone⟩ := S.closedCone_of_oneSector a h.1.1 (h.2 rfl)
    obtain ⟨ni,nj,ij⟩ := ne_of_oriented cone.2.2.2.1
    refine ⟨⟨.cone a.val i.val j.val,true⟩,List.mem_cons_of_mem _ ?_,⟨a,i,j,rfl,rfl,rfl,cone⟩⟩
    refine List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr cone.2.1,
      List.mem_filterMap.mpr ⟨j.val,List.mem_range.mpr cone.2.2.1,?_⟩⟩
    simp [ni,nj,ij]
  · exact ⟨_,List.mem_cons_self,hit⟩

theorem triple_sector_clause (c u v x y z : ℕ) : valid [⟨.triple c u v x y z,false⟩,⟨.sector c u v,true⟩] :=
  S.imp_clause mode _ _ (fun hit => hit.1)

def tripleLabel (x y z : ℕ) (j : Fin 3) := (![x,y,z] : Fin 3 → ℕ) j

theorem triple_side_clause (c u v x y z : ℕ) (j : Fin 3) (last : Bool) :
    valid [⟨.triple c u v x y z,false⟩,wedgeSide c u v (tripleLabel x y z j) last] := by
  apply S.imp_clause
  intro hit
  change _ ∧ InSector _ _ _ _ _ ∧ InSector _ _ _ _ _ ∧ InSector _ _ _ _ _ at hit
  have target : InSector (extendSigns S.raw) c u v (tripleLabel x y z j) := by
    fin_cases j
    · exact hit.2.1
    · exact hit.2.2.1
    · exact hit.2.2.2
  cases last
  · exact (holds_directed ..).mpr target.1
  · exact (holds_directed ..).mpr target.2

def tripleChoices (l r : ℕ) : List SignatureLiteral :=
  let left := List.range l
  let right := (List.range r).map (fun a : ℕ => l + a)
  left.flatMap fun c => left.flatMap fun u => left.flatMap fun v =>
    if c=u ∨ c=v ∨ u=v then [] else
    right.flatMap fun x => right.flatMap fun y => right.filterMap fun z =>
      if x<y ∧ y<z then some ⟨.triple c u v x y z,true⟩ else none

theorem triple_choices (offending : ∃ c u v, S.SelectedSector mode c u v ∧
    ThreeInSector (l:=l) (r:=r) (extendSigns S.sign) c u v) : valid (tripleChoices l r) := by
  obtain ⟨c,u,v,selection,many⟩ := offending
  obtain ⟨x,y,z,xr,xy,yz,good⟩ := S.sorted_offending_sector mode c u v selection many
  obtain ⟨cu,cv,uv⟩ := ne_of_oriented selection.1.2.2.2.1
  have right (i : Fin (l+r)) (il : l ≤ i.val) : i.val ∈ (List.range r).map (fun a : ℕ => l + a) :=
    List.mem_map.mpr ⟨i.val-l,List.mem_range.mpr (by have := i.isLt; omega),by omega⟩
  refine ⟨⟨.triple c.val u.val v.val x.val y.val z.val,true⟩,?_,?_⟩
  · unfold tripleChoices
    refine List.mem_flatMap.mpr ⟨c.val,List.mem_range.mpr selection.1.1,List.mem_flatMap.mpr
      ⟨u.val,List.mem_range.mpr selection.1.2.1,List.mem_flatMap.mpr ⟨v.val,List.mem_range.mpr selection.1.2.2.1,?_⟩⟩⟩
    simp only [cu,cv,uv,or_self,if_false]
    refine List.mem_flatMap.mpr ⟨x.val,right x xr,List.mem_flatMap.mpr ⟨y.val,right y (xr.trans xy.le),
      List.mem_filterMap.mpr ⟨z.val,right z (xr.trans (xy.trans yz).le),?_⟩⟩⟩
    simp [show x.val<y.val from xy,show y.val<z.val from yz]
  · exact ⟨⟨c,u,v,rfl,rfl,rfl,selection⟩,by simpa [InSector] using good.2.1,
      by simpa [InSector] using good.2.2.1,by simpa [InSector] using good.2.2.2⟩

end SignatureObstruction
end
end ConvexHoles
