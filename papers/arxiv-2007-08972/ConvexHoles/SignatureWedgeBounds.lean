import ConvexHoles.SignatureModel

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

namespace DividedLabels
variable {A B : Finset (Space 2)} (R : DividedLabels A B)
local notation "I" => Fin (A.card+B.card)
private abbrev original (i : Fin (A.card+B.card)) : Space 2 := (R.labels i).val

private theorem sector_for_left (gp : GeneralPosition (A∪B)) (c u v : I)
    (uL : u.val<A.card) (vL : v.val<A.card) (cu : c≠u) (cv : c≠v) (uv : u≠v) :
    ∃ i j : I,i.val<A.card ∧ j.val<A.card ∧ R.sign c i j=true ∧
      ∀p : I,p≠c → p≠i → p≠j → p≠u ∧ p≠v ∧
        (R.original p∈planarWedge (R.original c) (R.original u) (R.original v) ↔ InSector R.sign c i j p) := by
  obtain ⟨i,j,swap,ori,test⟩ := R.sector gp c u v cu cv uv
  rcases swap with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨i,j,uL,vL,ori,fun p pc pi pj => ⟨pi,pj,test p pc pi pj⟩⟩
  · exact ⟨i,j,vL,uL,ori,fun p pc pi pj => ⟨pj,pi,test p pc pj pi⟩⟩

theorem divided_of_rich_sector (gp : GeneralPosition (A∪B)) (convexLeft oneSector : Bool)
    (finite : FiniteWedgeBound A.card B.card convexLeft oneSector)
    (convex : convexLeft=true→ConvexPosition A)
    (c u v : I) (cL : c.val<A.card) (uL : u.val<A.card) (vL : v.val<A.card)
    (cu : c≠u) (cv : c≠v) (uv : u≠v)
    (adj : ∀p : I,p.val<A.card → R.original p∈planarWedge (R.original c) (R.original u) (R.original v) → p=c ∨ p=u ∨ p=v)
    (cone : oneSector=true → ∃ a b : I,a.val<A.card ∧ b.val<A.card ∧ c≠a ∧ c≠b ∧ a≠b ∧
      ∀p : I,R.original p∈planarWedge (R.original c) (R.original a) (R.original b))
    (x y z : I) (xR : A.card ≤ x.val) (yR : A.card ≤ y.val) (zR : A.card ≤ z.val)
    (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (rich : ∀p∈({x,y,z} : Finset I),R.original p∈planarWedge (R.original c) (R.original u) (R.original v)) :
    (dividedHoles A B).Nonempty := by
  obtain ⟨i,j,iL,jL,ori,test⟩ := R.sector_for_left gp c u v uL vL cu cv uv
  have lhs : LeftSector (l:=A.card) (r:=B.card) R.sign c i j := by
    refine ⟨cL,iL,jL,ori,?_⟩
    intro p pL pc pi pj hit
    obtain ⟨pu,pv,check⟩ := test p pc pi pj
    exact (adj p pL (check.mpr hit)).elim pc (fun h => h.elim pu pv)
  have inside (p : I) (pR : A.card ≤ p.val) (here : p∈({x,y,z} : Finset I)) : InSector R.sign c i j p := by
    have ne {q : I} (low : q.val<A.card) : p≠q := by intro e; subst q; omega
    exact (test p (ne cL) (ne iL) (ne jL)).2.2.mp (rich p here)
  have triple : ThreeInSector (l:=A.card) (r:=B.card) R.sign c i j :=
    ⟨x,y,z,xR,yR,zR,xy,xz,yz,inside x xR (by simp),inside y yR (by simp),inside z zR (by simp)⟩
  have single (h : oneSector=true) : OneSector (l:=A.card) (r:=B.card) R.sign c := by
    obtain ⟨a,b,al,bl,ca,cb,ab,all⟩ := cone h
    obtain ⟨i,j,il,jl,ori,check⟩ := R.sector_for_left gp c a b al bl ca cb ab
    exact ⟨i,j,il,jl,ori,fun p pc pi pj => (check p pc pi pj).2.2.mp (all p)⟩
  have h := finite R.sign R.packet
  rw [R.extend gp] at h
  obtain ⟨w,cross,cycle⟩ := h (fun v => R.convex_no_left_triangle (convex v)) c i j lhs single triple
  exact R.cycle gp cross cycle
end DividedLabels

def AllInVertexCone (A B : Finset (Space 2)) (c : Space 2) : Prop :=
  ∃ u∈A,∃ v∈A,c≠u ∧ c≠v ∧ u≠v ∧ ∀p∈A∪B,p∈planarWedge c u v

/-- Geometric transfer shared by Lemmas 15–17. Every angular wedge of A
with no intervening left vertex has at most two right points if the finite
search for those side sizes and hypotheses succeeds. -/
theorem geometric_wedge_from_finite (A B : Finset (Space 2)) (gp : GeneralPosition (A∪B))
    (convexLeft oneSector : Bool) (finite : FiniteWedgeBound A.card B.card convexLeft oneSector)
    (hcv : convexLeft=true → ConvexPosition A) (hb : B.Nonempty)
    (L : Space 2 →ₗ[ℝ] ℝ) (sep : ∀a∈A,∀b∈B,L a<L b) (none : ¬(dividedHoles A B).Nonempty)
    (c u v : Space 2) (ca : c∈A) (ua : u∈A) (va : v∈A) (cu : c≠u) (cv : c≠v) (uv : u≠v)
    (adj : ∀p∈A,p∈planarWedge c u v → p=c ∨ p=u ∨ p=v)
    (cone : oneSector=true → AllInVertexCone A B c) :
    (B.filter (·∈planarWedge c u v)).card≤2 := by
  by_contra! many
  let R := chooseDividedLabels A B ⟨c,ca⟩ hb L sep
  let I := Fin (A.card+B.card)
  let ix (p : Space 2) (hp : p∈A∪B) : I := R.labels.symm ⟨p,hp⟩
  have val (p) (hp : p∈A∪B) : (R.labels (ix p hp)).val=p := congrArg Subtype.val (R.labels.apply_symm_apply _)
  let ai (p) (hp : p∈A) := ix p (Finset.mem_union_left B hp)
  let bi (p) (hp : p∈B) := ix p (Finset.mem_union_right A hp)
  have av (p) (hp : p∈A) : (R.labels (ai p hp)).val=p := val ..
  have bv (p) (hp : p∈B) : (R.labels (bi p hp)).val=p := val ..
  have left (p) (hp : p∈A) : (ai p hp).val<A.card := (R.left _).mp ((congrArg (fun z => z∈A) (av p hp)).mpr hp)
  have right (p) (hp : p∈B) : A.card ≤ (bi p hp).val := (R.right _).mp ((congrArg (fun z => z∈B) (bv p hp)).mpr hp)
  have ai_ne {p q} {hp : p∈A} {hq : q∈A} (ne : p≠q) : ai p hp≠ai q hq := by
    intro e
    exact ne ((av p hp).symm.trans ((congrArg (fun i => (R.labels i).val) e).trans (av q hq)))
  have bi_ne {p q} {hp : p∈B} {hq : q∈B} (ne : p≠q) : bi p hp≠bi q hq := by
    intro e
    exact ne ((bv p hp).symm.trans ((congrArg (fun i => (R.labels i).val) e).trans (bv q hq)))
  obtain ⟨S,sub,sz⟩ := Finset.exists_subset_card_eq (by omega : 3≤(B.filter (·∈planarWedge c u v)).card)
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp sz
  have xm := mem_filter.mp (sub (show x∈({x,y,z}:Finset _) by simp))
  have ym := mem_filter.mp (sub (show y∈({x,y,z}:Finset _) by simp))
  have zm := mem_filter.mp (sub (show z∈({x,y,z}:Finset _) by simp))
  apply none
  refine R.divided_of_rich_sector gp convexLeft oneSector finite hcv (ai c ca) (ai u ua) (ai v va)
    (left c ca) (left u ua) (left v va) (ai_ne (hp:=ca) (hq:=ua) cu) (ai_ne (hp:=ca) (hq:=va) cv)
    (ai_ne (hp:=ua) (hq:=va) uv) ?_ ?_
    (bi x xm.1) (bi y ym.1) (bi z zm.1) (right x xm.1) (right y ym.1) (right z zm.1)
    (bi_ne (hp:=xm.1) (hq:=ym.1) xy) (bi_ne (hp:=xm.1) (hq:=zm.1) xz) (bi_ne (hp:=ym.1) (hq:=zm.1) yz) ?_
  · intro i low hit
    simp only [DividedLabels.original,av] at hit
    have eq (p) (hp : p∈A) (h : (R.labels i).val=p) : i=ai p hp :=
      R.labels.injective (Subtype.ext (h.trans (av p hp).symm))
    exact (adj _ ((R.left i).mpr low) hit).imp (eq c ca) (fun h => h.imp (eq u ua) (eq v va))
  · intro h
    obtain ⟨a,aa,b,ba,na,nb,ab,all⟩ := cone h
    refine ⟨ai a aa,ai b ba,left a aa,left b ba,ai_ne (hp:=ca) (hq:=aa) na,
      ai_ne (hp:=ca) (hq:=ba) nb,ai_ne (hp:=aa) (hq:=ba) ab,?_⟩
    intro i
    simp only [DividedLabels.original,av]
    exact all _ (R.labels i).property
  · intro i mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl|rfl <;> simp only [DividedLabels.original,av,bv]
    exacts [xm.2,ym.2,zm.2]

end
end ConvexHoles
