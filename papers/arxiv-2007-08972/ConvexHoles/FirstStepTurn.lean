import ConvexHoles.FirstWindowData
import ConvexHoles.IndexedDoubleQuad
import ConvexHoles.RunFirstGeometry
import Mathlib.Data.List.GetD

namespace ConvexHoles.ForwardOrder
open Finset
open scoped Classical
noncomputable section

/-- Claim 12.3. In the true sequence of wedge fibers, the unique point
after the first pair lies on the stated side of the line through the pair. -/
theorem first_step_turn {A B : Finset (Space 2)} {c : Space 2} (F : ForwardOrder A c)
    (gp : GeneralPosition (A∪B)) (sep : ∀a∈A,∀b∈B,a 0<b 0) (no : ¬(dividedHoles A B).Nonempty)
    (inj : Set.InjOn (fun x : Space 2=>x 0) (A∪B:Finset _)) (ca : c∈A)
    (inner : c∉(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (outer : ∀a∈A,c 0<a 0 → a∈(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (three : 3≤(forwardRays A c).card) {m v : Fin (forwardRays A c).card}
    (step : v.val=m.val+1) (next : v.val+1≤(forwardRays A c).card)
    {p q r s : Space 2} (first : wedgeOccupants A B c m.val={p,q}) (near : q 0<p 0)
    (middle : wedgeOccupants A B c v.val={r}) (nextMember : s∈wedgeOccupants A B c (v.val+1)) :
    planarOrientation q p r<0 := by
  let M := F.ray m
  let V := F.ray v
  have ma : M∈A := F.mem_left _
  have va : V∈A := F.mem_left _
  have fm : c 0<M 0 := F.right _
  have fv : c 0<V 0 := F.right _
  have clear (x) (xa : x∈A) (ne : x≠c) : x 0≠c 0 := fun e=>ne (inj (mem_union_left B xa) (mem_union_left B ca) e)
  obtain ⟨_,u,_,hi⟩ := F.adjacent_primitives gp ca sep inner clear m
  have lo := F.consecutive_primitive gp ca sep step
  have ua := hi.last
  have pm : p∈wedgeOccupants A B c m.val := first ▸ (by simp)
  have qm : q∈wedgeOccupants A B c m.val := first ▸ (by simp)
  have rm : r∈wedgeOccupants A B c v.val := middle ▸ (by simp)
  obtain ⟨pb,ip⟩ := mem_filter.mp pm
  obtain ⟨qb,iq⟩ := mem_filter.mp qm
  obtain ⟨rb,ir⟩ := mem_filter.mp rm
  obtain ⟨sb,is⟩ := mem_filter.mp nextMember
  have pw := (mem_filter.mp (hi.right ▸ pm)).2
  have qw := (mem_filter.mp (hi.right ▸ qm)).2
  have rw_ := (mem_filter.mp (lo.right ▸ rm)).2
  have av {x} (xa : x∈A) := mem_union_left B xa
  have bv {x} (xb : x∈B) := mem_union_right A xb
  have cross {x y} (xa : x∈A) (yb : y∈B) : x≠y := fun e=>(sep x xa y yb).ne (congrArg (fun z : Space 2=>z 0) e)
  have cu : c≠u := by rintro rfl; have := hi.positive; simpa using this
  have cm : c≠M := fun e=>fm.ne (congrArg (fun z : Space 2=>z 0) e)
  have cv : c≠V := fun e=>fv.ne (congrArg (fun z : Space 2=>z 0) e)
  have um : u≠M := by intro e; have t := hi.positive; change 0<planarOrientation c M u at t; simp [e] at t
  have mv : M≠V := by intro e; have t := lo.positive; change 0<planarOrientation c V M at t; simp [e] at t
  have uv : u≠V := by intro e; have t := hi.positive; change 0<planarOrientation c M u at t; rw [e,orientation_swap] at t; linarith [lo.positive]
  have pq : p≠q := fun e=>near.ne (congrArg (fun z : Space 2=>z 0) e.symm)

  have pr : p≠r := by intro e; rw [e] at ip; omega
  have ps : p≠s := by intro e; rw [e] at ip; omega
  have qr : q≠r := by intro e; rw [e] at iq; omega
  have qs : q≠s := by intro e; rw [e] at iq; omega
  have rs : r≠s := by intro e; rw [e] at ir; omega
  let Z := [c,u,M,V,p,q,r,s]
  let P (i : ℕ) : Space 2 := Z.getD i c
  have nodup : Z.Nodup := by
    simp [Z,cu,cm,cv,um,uv,mv,pq,pr,ps,qr,qs,rs,cross ca pb,cross ca qb,cross ca rb,cross ca sb,
      cross ua pb,cross ua qb,cross ua rb,cross ua sb,cross ma pb,cross ma qb,cross ma rb,cross ma sb,
      cross va pb,cross va qb,cross va rb,cross va sb]
  have zin (i : ℕ) (hi : i<8) : P i∈A∪B := by
    interval_cases i
    exacts [av ca,av ua,av ma,av va,bv pb,bv qb,bv rb,bv sb]
  have inject : Set.InjOn (fun i=>P i 0) (Set.Iio 8) := by
    intro i im j jm eq
    have ix : i<Z.length := im
    have jx : j<Z.length := jm
    have eq_ := inj (zin i im) (zin j jm) eq
    change Z.getD i c=Z.getD j c at eq_
    rw [List.getD_eq_getElem Z c ix,List.getD_eq_getElem Z c jx] at eq_
    exact congrArg Fin.val ((List.nodup_iff_injective_get.mp nodup) (show Z.get ⟨i,ix⟩=Z.get ⟨j,jx⟩ from eq_))
  have left {i} (il : i<4) : P i∈A := by interval_cases i <;> first | exact ca | exact ua | exact ma | exact va
  have right {j} (jl : 4≤j) (jh : j<8) : P j∈B := by interval_cases j <;> first | exact pb | exact qb | exact rb | exact sb
  have strict {a b x} (aa : a∈A) (ba : b∈A) (xb : x∈B) (ab : a≠b) (pos : 0≤planarOrientation a b x) :
      0<planarOrientation a b x := pos.lt_of_ne (orientation_nonzero gp (av aa) (av ba) (bv xb) ab (cross aa xb) (cross ba xb)).symm
  have upperX {x} (xb : x∈B) (xw : x∈planarWedge c M u) : 0<planarOrientation c M x ∧ 0<planarOrientation c x u := by
    obtain ⟨h₁,h₂⟩ := (mem_wedge_iff_sides hi.positive).mp xw
    exact ⟨strict ca ma xb cm h₁,h₂.lt_of_ne (orientation_nonzero gp (av ca) (bv xb) (av ua) (cross ca xb) cu (cross ua xb).symm).symm⟩
  have lowerX : 0<planarOrientation c V r ∧ 0<planarOrientation c r M := by
    obtain ⟨h₁,h₂⟩ := (mem_wedge_iff_sides lo.positive).mp rw_
    exact ⟨strict ca va rb cv h₁,h₂.lt_of_ne (orientation_nonzero gp (av ca) (bv rb) (av ma) (cross ca rb) cm (cross ma rb).symm).symm⟩
  have slope : raySlope c s<raySlope c V := (F.below_iff v s).mpr (by omega)
  have lastAngle := (orientation_pos_iff_slope_lt (sep c ca s sb) fv).mpr slope
  let L := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).toLinearMap.toAffineMap
  obtain ⟨_,mq,uq,_⟩ := wedge_triangle_of_no_pentagon gp no L sep ca ma ua qb pb hi.positive hi.clean qw pw
    (by intro y yb yw; have ym : y∈({p,q}:Finset _) := first ▸ hi.right ▸ mem_filter.mpr ⟨yb,yw⟩
        simp only [mem_insert,mem_singleton] at ym; rcases ym with rfl|rfl; exacts [near.le,le_rfl]) near
  have posChord (x : Space 2) (xb : x∈B) (nearby : m.val≤wedgeIndex A c x ∧ wedgeIndex A c x≤v.val+1) :
      0<planarOrientation M V x := by
    have h := F.neighboring_chord gp sep no ca clear outer three step xb nearby
    have e : planarOrientation M V x= -planarOrientation V M x := by unfold planarOrientation; ring
    rw [e]; exact neg_pos.mpr h
  have chord (j) (jl : 4≤j) (jh : j<8) : 0<planarOrientation M V (P j) := by
    interval_cases j
    exacts [posChord p pb (by omega),posChord q qb (by omega),posChord r rb (by omega),posChord s sb (by omega)]
  have seven : (range 7).image P={c,u,M,V,p,q,r} := by
    have eq : range 7=({0,1,2,3,4,5,6}:Finset ℕ) := by decide
    rw [eq]; simp only [image_insert,image_singleton]; rfl
  have upper : ¬(IsHole {c,u,M,V,p,q,r} {u,p,q,r} ∧ ConvexPosition (insert s {u,p,q,r})) :=
    first_window_no_extension gp ca sep clear fm fv hi lo uv first middle
      (fun _=>⟨p,by simp,(cross ua pb).symm,(cross ca pb).symm,pw⟩)
      (by simp [cross ua pb,cross ua qb,cross ua rb,pq,pr,qr])
      ⟨⟨u,mem_inter.mpr ⟨by simp,ua⟩⟩,⟨p,mem_inter.mpr ⟨by simp,pb⟩⟩⟩ sb
      (by simp [(cross ua sb).symm,ps.symm,qs.symm,rs.symm]) no
  have lower : ¬(IsHole {c,u,M,V,p,q,r} {M,V,p,r} ∧ ConvexPosition (insert s {M,V,p,r})) :=
    first_window_no_extension gp ca sep clear fm fv hi lo uv first middle
      (fun uh=>False.elim ((by simp [um,uv,cross ua pb,cross ua rb] : u∉({M,V,p,r}:Finset _)) uh))
      (by simp [mv,cross ma pb,cross ma rb,cross va pb,cross va rb,pr])
      ⟨⟨M,mem_inter.mpr ⟨by simp,ma⟩⟩,⟨p,mem_inter.mpr ⟨by simp,pb⟩⟩⟩ sb
      (by simp [(cross ma sb).symm,(cross va sb).symm,ps.symm,rs.symm]) no
  apply DoubleRun.turn_of_two_extensions gp zin inject (fun i il j jl jh=>sep _ (left il) _ (right jl jh))
    fm fv near hi.positive lo.positive (upperX pb pw).1 (upperX pb pw).2 (upperX qb qw).1 (upperX qb qw).2
    lowerX.1 lowerX.2 lastAngle chord mq uq
  · simpa only [seven,image_insert,image_singleton,show P 1=u from rfl,show P 4=p from rfl,
      show P 5=q from rfl,show P 6=r from rfl,show P 7=s from rfl] using upper
  · simpa only [seven,image_insert,image_singleton,show P 2=M from rfl,show P 3=V from rfl,
      show P 4=p from rfl,show P 6=r from rfl,show P 7=s from rfl] using lower

end
end ConvexHoles.ForwardOrder
