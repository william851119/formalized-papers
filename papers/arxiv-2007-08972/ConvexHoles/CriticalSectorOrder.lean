import ConvexHoles.CriticalSectorChart
import ConvexHoles.CriticalCone
import ConvexHoles.OuterWedgeEnds

namespace ConvexHoles.CriticalSector
open Finset Set
open scoped Classical
noncomputable section

/-- A real index for the nonempty part of the full circular fan. The two
outer rays are its endpoints. Every other left ray is strictly between the
two antipodal directions at parameters one and two. -/
structure FanOrder (A B : Finset (Space 2)) (c : Space 2) where
  ang : Space 2 → ℝ
  u : Space 2
  v : Space 2
  u_mem : u∈A.erase c
  v_mem : v∈A.erase c
  first : ang u=0
  last : ang v=3
  middle : ∀p∈A.erase c,p≠u → p≠v → 1<ang p ∧ ang p<2
  bounds : ∀p∈(A∪B).erase c,ang p∈Set.Icc (0:ℝ) 3
  inj : Set.InjOn ang (((A∪B).erase c : Finset _):Set _)
  interval : ∀p∈(A∪B).erase c,∀q∈(A∪B).erase c,ang p<ang q → ang q<ang p+2 →
    ∀z∈(A∪B).erase c,z∈planarWedge c p q ↔ ang p≤ang z ∧ ang z≤ang q
  span : ∀p∈B,∀q∈B,ang q<ang p+2
  convex_u : ConvexPosition (A.erase u)
  convex_v : ConvexPosition (A.erase v)

theorem two_outer_fan {A B : Finset (Space 2)} {c : Space 2}
    (gp : GeneralPosition (A∪B)) (ca : c∈A) (inner : c∉(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (sep : ∀a∈A,∀b∈B,a 0<b 0) (inj : Set.InjOn (fun p : Space 2=>p 0) (A:Set _))
    (sz : 4≤A.card) (two : (outerIn A B).card=2) (crit : CriticalSplit A B) (nb : ¬ConvexPosition B) :
    Nonempty (FanOrder A B c) := by
  let S := (A∪B).erase c
  obtain ⟨u,ou,ul⟩ := exists_backward_outer ca inner sep inj
  have rest : ((outerIn A B).erase u).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem ou,two]
    decide
  obtain ⟨v,hv⟩ := rest
  obtain ⟨vu,ov⟩ := mem_erase.mp hv
  have ua := (mem_filter.mp ou).1
  have va := (mem_filter.mp ov).1
  have pair : ({u,v} : Finset _) = outerIn A B := eq_of_subset_of_card_le
    (insert_subset ou (singleton_subset_iff.mpr ov)) (by simp [two,vu.symm])
  have ci : c∈convexHull ℝ (A.erase c:Set _) := not_not.mp (fun h=>inner ((extreme_iff_not_in_erase ca).mpr h))
  have co := inside_not_outer (B:=B) ca ci
  have uc : u≠c := fun e=>co (e ▸ ou)
  have vc : v≠c := fun e=>co (e ▸ ov)
  have cm := Finset.mem_union_left B ca
  have um := Finset.mem_union_left B ua
  have vm := Finset.mem_union_left B va
  have dis : Disjoint A B := Finset.disjoint_left.mpr (fun x xa xb=>(sep x xa x xb).false)
  have del (e) (oe : e∈outerIn A B) : ConvexPosition (A.erase e) := by
    obtain ⟨ea,ext⟩ := mem_filter.mp oe
    exact (crit e (mem_union_left B ea) ext).resolve_right
      (by simpa only [erase_eq_of_notMem (Finset.disjoint_left.mp dis ea)] using nb)
  let f := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).toLinearMap.toAffineMap
  have empty := critical_edge_wedge gp f sep ua va ca vu.symm uc vc (mem_filter.mp ou).2
    (mem_filter.mp ov).2 (fun x xa ext=>by
      have hx : x∈outerIn A B := mem_filter.mpr ⟨xa,ext⟩
      simpa [←pair] using hx)
  obtain ⟨K⟩ := reflex_coordinates gp cm um vm uc.symm vc.symm vu.symm
  have frm := orientation_nonzero gp cm um vm uc.symm vc.symm vu.symm
  have own (p : Space 2) : p=c+K.α p • (u-c)+K.β p • (v-c) := by
    ext i
    exact K.eval (EuclideanSpace.proj (𝕜:=ℝ) i).toLinearMap.toAffineMap p
  have neg {p} (pa : p∈A) (pc : p≠c) (pu : p≠u) (pv : p≠v) : K.α p<0 ∧ K.β p<0 := by
    obtain ⟨r,s,hr,hs,e⟩ := critical_opposite_cone gp sz crit dis nb vu.symm pair.symm ca ci pa pu pv
    have coeff (g : Space 2 →ᵃ[ℝ] ℝ) :
        g p=g c+r*(g c-g u)+s*(g c-g v) := by
      have rew : p=c+(-r) • (u-c)+(-s) • (v-c) := by rw [e]; module
      rw [rew,affine_on_coordinates]
      ring
    have a := coeff K.α
    have b := coeff K.β
    simp only [K.αc,K.αu,K.αv,K.βc,K.βu,K.βv] at a b
    have zero (x : Space 2) (xa : x∈A) (cx : c≠x) (px : p≠x) (t : ℝ)
        (hh : p=c+t • (x-c)) : False := by
      apply orientation_nonzero gp cm (mem_union_left B xa) (mem_union_left B pa) cx pc.symm px.symm
      rw [hh]
      simp only [planarOrientation,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
      ring
    have nr : r≠0 := by
      rintro rfl
      apply zero v va vc.symm pv (-s)
      rw [e]
      simp
      module
    have ns : s≠0 := by
      rintro rfl
      apply zero u ua uc.symm pu (-r)
      rw [e]
      simp
      module
    constructor <;> linarith [lt_of_le_of_ne hr nr.symm,lt_of_le_of_ne hs ns.symm]
  have rays (p : Space 2) (mem : p∈S) : Nonempty (RayData K p) := by
    by_cases eu : p=u
    · subst p
      exact ⟨⟨0,1,by constructor <;> norm_num,zero_lt_one,by norm_num [K.αu,dx],by norm_num [K.βu,dy]⟩⟩
    by_cases ev : p=v
    · subst p
      exact ⟨⟨3,1,by constructor <;> norm_num,zero_lt_one,by norm_num [K.αv,dx],by norm_num [K.βv,dy]⟩⟩
    obtain ⟨pc,pm⟩ := mem_erase.mp mem
    have nz : K.α p≠0 ∨ K.β p≠0 := by
      by_contra! z
      exact pc (by simpa [z.1,z.2] using own p)
    have outside : K.α p≤0 ∨ K.β p≤0 := by
      rcases mem_union.mp pm with pa|pb
      · exact .inl (neg pa pc eu ev).1.le
      · by_contra! pos
        exact Set.disjoint_left.mp empty ⟨_,_,pos.1.le,pos.2.le,own p⟩ pb
    obtain ⟨t,ht,r,hr,a,b⟩ := ray_parameter nz outside
    exact ⟨⟨t,r,ht,hr,a,b⟩⟩
  let P (p) (hp : p∈S) := (rays p hp).some
  let ang (p) := if h : p∈S then (P p h).t else 0
  have val {p} (hp : p∈S) : ang p=(P p hp).t := dif_pos hp
  have left {p} (hp : p∈A.erase c) : p∈S :=
    mem_erase.mpr ⟨(mem_erase.mp hp).1,mem_union_left _ (mem_erase.mp hp).2⟩
  have right {p} (hp : p∈B) : p∈S :=
    mem_erase.mpr ⟨fun eq=>Finset.disjoint_left.mp dis ca (eq ▸ hp),mem_union_right _ hp⟩
  have us : u∈A.erase c := mem_erase.mpr ⟨uc,ua⟩
  have vs : v∈A.erase c := mem_erase.mpr ⟨vc,va⟩
  refine ⟨⟨ang,u,v,us,vs,?_,?_,?_,fun p hp=>by rw [val hp]; exact (P p hp).bounds,
    ?_,?_,?_,del u ou,del v ov⟩⟩
  · let D := P u (left us)
    have a := D.x
    have b := D.y
    rw [K.αu] at a
    rw [K.βu] at b
    have yy := (mul_eq_zero.mp b.symm).resolve_left D.positive.ne'
    have xx : 0<dx D.t := (mul_pos_iff_of_pos_left D.positive).mp (a ▸ zero_lt_one)
    rw [val (left us)]
    change D.t=0
    by_cases h : D.t≤1
    · simp [dy,h] at yy
      exact yy
    · simp only [dy,if_neg h] at yy
      have e : D.t=2 := by linarith
      norm_num [e,dx] at xx
  · let D := P v (left vs)
    have a := D.x
    have b := D.y
    rw [K.αv] at a
    rw [K.βv] at b
    have xx := (mul_eq_zero.mp a.symm).resolve_left D.positive.ne'
    have yy : 0<dy D.t := (mul_pos_iff_of_pos_left D.positive).mp (b ▸ zero_lt_one)
    rw [val (left vs)]
    change D.t=3
    by_cases h : D.t≤2
    · simp only [dx,if_pos h] at xx
      have e : D.t=1 := by linarith
      norm_num [e,dy] at yy
    · simp only [dx,if_neg h] at xx
      linarith
  · intro p hp pu pv
    obtain ⟨a,b⟩ := neg (mem_erase.mp hp).2 (mem_erase.mp hp).1 pu pv
    rw [val (left hp)]
    exact (P p (left hp)).middle a b
  · intro p hp q hq eq
    exact (P p hp).injective_dir gp (P q hq) cm (mem_erase.mp hp).2 (mem_erase.mp hq).2
      (mem_erase.mp hp).1.symm (mem_erase.mp hq).1.symm (by simpa only [val hp,val hq] using eq)
  · intro p hp q hq lt sh z hz
    simpa only [val hp,val hq,val hz] using (P p hp).wedge (P q hq) (P z hz) frm
      (by simpa only [val hp,val hq] using lt) (by simpa only [val hp,val hq] using sh)
  · intro p hp q hq
    have fwd (b) (hb : b∈B) :
        0<(u 0-c 0)*dx (P b (right hb)).t+(v 0-c 0)*dy (P b (right hb)).t := by
      have eq := (P b (right hb)).coordinate 0
      have pos : 0<(P b (right hb)).scale*(dx (P b (right hb)).t*(u 0-c 0)+dy (P b (right hb)).t*(v 0-c 0)) := by
        linarith only [sep c ca b hb,eq]
      simpa only [mul_comm (dx _),mul_comm (dy _)] using (mul_pos_iff_of_pos_left (P b (right hb)).positive).mp pos
    rw [val (right hp),val (right hq)]
    exact forward_span (.inl (sub_nonpos.mpr ul.le)) (P p (right hp)).bounds.1 (P q (right hq)).bounds.2 (fwd p hp) (fwd q hq)

end
end ConvexHoles.CriticalSector
