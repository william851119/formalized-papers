import ConvexHoles.TripleWedgeSigns
import ConvexHoles.TripleWedgeSector
import ConvexHoles.WedgeComparison

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

private theorem three_on_each_side {α : Type*} [DecidableEq α]
    {Q A B : Finset α} (four : Q.card=4) (three : B.card≤3) (sub : Q⊆A∪B) :
    (Q∩A).Nonempty := by
  by_contra none
  have qb : Q⊆B := fun q hq => (mem_union.mp (sub hq)).resolve_left
    (fun ha => none ⟨q,mem_inter.mpr ⟨hq,ha⟩⟩)
  have := card_le_card qb
  omega

/-- The actual signs of a truncated wedge satisfy every sector condition used
in the finite seven-point argument of Claims 22.1 and 22.2. -/
theorem triple_wedge_realization {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (no : ¬(dividedHoles A B).Nonempty) (h : Space 2 →ᵃ[ℝ] ℝ)
    (sep : ∀a∈A,∀b∈B,h a<h b) (P : Fin 7 → Space 2) {c u v x y z s : Fin 7}
    (allV : ∀i,P i∈A∪B) (hc : P c∈A) (hu : P u∈A) (hv : P v∈A)
    (hx : P x∈B) (hy : P y∈B) (hz : P z∈B) (hs : P s∈B)
    (ori : 0<planarOrientation (P c) (P u) (P v))
    (wx : P x∈planarWedge (P c) (P u) (P v)) (wy : P y∈planarWedge (P c) (P u) (P v))
    (wz : P z∈planarWedge (P c) (P u) (P v)) (wo : P s∉planarWedge (P c) (P u) (P v))
    (xy : h (P x)<h (P y)) (yz : h (P y)<h (P z))
    (adj : ∀a∈A,a∈planarWedge (P c) (P u) (P v) → a=P c ∨ a=P u ∨ a=P v)
    (first : ∀b∈B,b∈planarWedge (P c) (P u) (P v) → h b≤h (P z) → b=P x ∨ b=P y ∨ b=P z) :
    TripleWedgeSigns (fun i j k => tripleSign (P i) (P j) (P k)) c u v x y z s := by
  let M : Finset (Space 2) := {P c,P u,P v,P x,P y,P z}
  let L : Finset (Space 2) := {P c,P u,P v}
  let R : Finset (Space 2) := {P x,P y,P z}
  have memLR : M=L∪R := by ext; simp [M,L,R]; tauto
  have left : L⊆A := insert_subset hc (insert_subset hu (singleton_subset_iff.mpr hv))
  have right : R⊆B := insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  have small (a b d : Space 2) : ({a,b,d}:Finset _).card≤3 := by
    exact (card_insert_le ..).trans (Nat.succ_le_succ (card_le_two ..))
  have distinct {a b d : Space 2} (pos : 0<planarOrientation a b d) : a≠b ∧ a≠d ∧ b≠d := by
    refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> simp [planarOrientation,mul_comm] at pos
  have o : tripleSign (P c) (P u) (P v)=true := decide_eq_true ori
  have dis {a b : Space 2} (aA : a∈A) (bB : b∈B) : a≠b := fun e => (sep a aA b bB).ne (congrArg h e)
  have wedge {i} (iB : P i∈B) := mem_wedge_iff_signs gp (allV c) (allV u) (allV v) (allV i)
    (distinct ori).1 (distinct ori).2.1 (dis hc iB) (dis hu iB) (dis hv iB) o
  have least (b) (bB : b∈B) (bw : b∈planarWedge (P c) (P u) (P v)) : h (P x)≤h b := by
    rcases le_or_gt (h b) (h (P z)) with low|high
    · rcases first b bB bw low with e|e|e <;> rw [e] <;> first | exact le_rfl | exact xy.le | exact (xy.trans yz).le
    · exact (xy.trans (yz.trans high)).le
  have tri {i} (iB : P i∈B) (wi : P i∈planarWedge (P c) (P u) (P v)) (xi : h (P x)<h (P i)) :
      InEitherTriangle (fun a b d => tripleSign (P a) (P b) (P d)) x u i v := by
    have info := wedge_triangle_of_no_pentagon gp no h sep hc hu hv hx iB ori adj wx wi least xi
    have o₁ := info.2.1
    have o₂ := info.2.2.1
    have ccw : 0<planarOrientation (P u) (P i) (P v) := by
      by_contra! bad
      have nz := orientation_nonzero gp (allV u) (allV i) (allV v) (dis hu iB) (distinct ori).2.2 (dis hv iB).symm
      have rev : 0<planarOrientation (P u) (P v) (P i) := by
        rw [orientation_swap (P u) (P i) (P v)]
        exact neg_pos.mpr (bad.lt_of_ne nz)
      have reorder : ({P u,P v,P i}:Set _)={P u,P i,P v} := by
        ext q; simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; tauto
      have flip : P x∈convexHull ℝ ({P u,P v,P i}:Set _) := reorder.symm ▸ info.1
      have neg := ((mem_triangle_iff_sides rev).mp flip).2.2
      rw [orientation_cyclic (P i) (P u) (P x),orientation_swap (P u) (P i) (P x)] at neg
      linarith
    have last := ((mem_triangle_iff_sides ccw).mp info.1).2.2
    have nz := orientation_nonzero gp (allV v) (allV u) (allV x) (distinct ori).2.2.symm (dis hv hx) (dis hu hx)
    exact Or.inl ⟨decide_eq_true ccw,decide_eq_true o₁,decide_eq_true o₂,decide_eq_true (last.lt_of_ne nz.symm)⟩
  have island : HullIsland M (A∪B) := triple_wedge_island h sep hc hu hv hx hy hz wx wy wz xy yz adj first
  refine ⟨⟨o,((wedge hx).mp wx).1,((wedge hx).mp wx).2,((wedge hy).mp wy).1,((wedge hy).mp wy).2,
    ((wedge hz).mp wz).1,((wedge hz).mp wz).2,fun t => wo ((wedge hs).mpr t)⟩,
    tri hy wy xy,tri hz wz (xy.trans yz),?_⟩
  intro a b k d e f p labels abc abd acd bcd spa spd skd
  simp only [tripleSign,decide_eq_true_eq] at abc abd acd bcd spa spd skd
  let Q : Finset (Space 2) := {P a,P b,P k,P d}
  have eqM : ({P a,P b,P k,P d,P e,P f}:Finset _)=M := by
    simpa only [image_insert,image_singleton,M] using congrArg (Finset.image P) labels
  have sub : Q⊆M := by rw [←eqM]; intro w hw; simp only [Q,mem_insert,mem_singleton] at hw ⊢; tauto
  have qcard : Q.card=4 := by
    simp [Q,(distinct abc).1,(distinct abc).2.1,(distinct abc).2.2,(distinct abd).2.1,
      (distinct abd).2.2,(distinct acd).2.2]
  have qlr : Q⊆L∪R := memLR ▸ sub
  have qrl : Q⊆R∪L := union_comm L R ▸ qlr
  have both : (Q∩A).Nonempty ∧ (Q∩B).Nonempty :=
    ⟨(three_on_each_side qcard (small ..) qlr).mono (fun _ hw => mem_inter.mpr ⟨(mem_inter.mp hw).1,left (mem_inter.mp hw).2⟩),
     (three_on_each_side qcard (small ..) qrl).mono (fun _ hw => mem_inter.mpr ⟨(mem_inter.mp hw).1,right (mem_inter.mp hw).2⟩)⟩
  obtain ⟨q,qM,out,h₁,h₂,h₃,h₄⟩ := island_sector_witness gp no island sub (allV p) both abc abd acd bcd ⟨spa,spd,skd⟩
  rw [←eqM] at qM
  have pick : q=P e ∨ q=P f := by
    simp only [Q,mem_insert,mem_singleton] at out qM
    tauto
  rcases pick with rfl|rfl
  · exact Or.inl ⟨decide_eq_true h₁,decide_eq_true h₂,decide_eq_true h₃,decide_eq_true h₄⟩
  · exact Or.inr ⟨decide_eq_true h₁,decide_eq_true h₂,decide_eq_true h₃,decide_eq_true h₄⟩

end
end ConvexHoles
