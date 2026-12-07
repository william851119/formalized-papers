import ConvexHoles.SignatureWedges

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- A potential obstruction to the small-case search. Its two fields are
exactly the local orientation condition and the absence of a divided cycle. -/
structure SignatureObstruction (l r : ℕ) where
  sign : Fin (l+r) → Fin (l+r) → Fin (l+r) → Bool
  packets : SortedPacketConstraints sign
  noCycle : ¬ ∃ w : Fin 5 ↪ Fin (l+r),
    CrossesColorCut (l:=l) (r:=r) w ∧ FiveCycleCertificate (extendSigns sign) w

namespace SignatureObstruction
variable {l r : ℕ} (S : SignatureObstruction l r)
local notation "I" => Fin (l+r)

def InsideCycle (w : Fin 5 → I) (p : I) : Prop :=
  ∀ i : Fin 5, extendSigns S.sign (w i) (w (i+1)) p = true

def ClosedCone (c u v : I) : Prop :=
  c.val < l ∧ u.val < l ∧ v.val < l ∧ extendSigns S.sign c u v = true ∧
  ∀ p, p ≠ c → p ≠ u → p ≠ v → InSector (extendSigns S.sign) c u v p

def SelectedSector (oneSector : Bool) (c u v : I) : Prop :=
  LeftSector (l:=l) (r:=r) (extendSigns S.sign) c u v ∧
    (oneSector = true → OneSector (l:=l) (r:=r) (extendSigns S.sign) c)

def SelectedTriple (oneSector : Bool) (c u v x y z : I) : Prop :=
  S.SelectedSector oneSector c u v ∧
  InSector (extendSigns S.sign) c u v x ∧
  InSector (extendSigns S.sign) c u v y ∧
  InSector (extendSigns S.sign) c u v z

theorem blocked_polygon (w : Fin 5 ↪ I) (cross : CrossesColorCut (l:=l) (r:=r) w)
    (support : ∀ i j : Fin 5, j ≠ i → j ≠ i+1 →
      extendSigns S.sign (w i) (w (i+1)) (w j) = true) :
    ∃ p : I, (∀ i, p ≠ w i) ∧ S.InsideCycle w p := by
  by_contra! neg
  apply S.noCycle
  refine ⟨w,cross,support,?_⟩
  intro p outside
  have fails : ¬∀ i : Fin 5, extendSigns S.sign (w i) (w (i+1)) p = true := neg p outside
  push_neg at fails
  obtain ⟨i,hi⟩ := fails
  exact ⟨i,Bool.eq_false_iff.mpr hi⟩

theorem closedCone_of_oneSector (c : I) (left : c.val<l)
    (h : OneSector (l:=l) (r:=r) (extendSigns S.sign) c) :
    ∃ u v, S.ClosedCone c u v := by
  obtain ⟨u,v,lu,lv,ori,cone⟩ := h
  exact ⟨u,v,left,lu,lv,ori,cone⟩

/-- A pair of adjacent rays containing three right points supplies a witness
with the right labels sorted. All six orderings represent the same sector. -/
theorem sorted_offending_sector (oneSector : Bool) (c u v : I)
    (sector : S.SelectedSector oneSector c u v)
    (many : ThreeInSector (l:=l) (r:=r) (extendSigns S.sign) c u v) :
    ∃ x y z : I, l ≤ x.val ∧ x < y ∧ y < z ∧ S.SelectedTriple oneSector c u v x y z := by
  obtain ⟨x,y,z,lx,ly,lz,hxy,hxz,hyz,ix,iy,iz⟩ := many
  rcases lt_or_gt_of_ne hxy with xy|yx <;> rcases lt_or_gt_of_ne hxz with xz|zx <;>
    rcases lt_or_gt_of_ne hyz with yz|zy
  · exact ⟨x,y,z,lx,xy,yz,sector,ix,iy,iz⟩
  · exact ⟨x,z,y,lx,xz,zy,sector,ix,iz,iy⟩
  · exact False.elim ((lt_asymm (xy.trans yz)) zx)
  · exact ⟨z,x,y,lz,zx,xy,sector,iz,ix,iy⟩
  · exact ⟨y,x,z,ly,yx,xz,sector,iy,ix,iz⟩
  · exact False.elim ((lt_asymm (yx.trans xz)) zy)
  · exact ⟨y,z,x,ly,yz,zx,sector,iy,iz,ix⟩
  · exact ⟨z,y,x,lz,zy,yx,sector,iz,iy,ix⟩

end SignatureObstruction
end
end ConvexHoles
