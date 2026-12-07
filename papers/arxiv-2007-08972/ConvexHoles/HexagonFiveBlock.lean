import ConvexHoles.HexagonCleanRun
import ConvexHoles.HexagonRunSigns
import Mathlib.Data.Fin.Rev

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical Fin.NatCast
noncomputable section

theorem signed_reverse (s : ℝ) (a b x : Pt) : sArea (-s) b a x=sArea s a b x := by
  unfold sArea planarOrientation; ring

/-- Five consecutive occupied triangles read in either orientation.
The sets and signed areas refer throughout to the original plane. -/
structure FiveBlock (V U : Finset Pt) (d : Pt) where
  s : ℝ
  sign : s=1 ∨ s= -1
  p : Fin 6 ↪ Pt
  q : Fin 5 ↪ Pt
  gp : GeneralPosition V
  island : IsIsland V U
  dc : d∈core (core U)
  outer : ∀j,p j∈layer U
  inner : ∀i,q i∈layer (core U)
  base : ∀i : Fin 5,∀x∈U,0≤sArea s (p i.castSucc) (p i.succ) x
  tri : ∀i : Fin 5,q i∈convexHull ℝ ({d,p i.castSucc,p i.succ}:Set Pt)
  unique : ∀i j : Fin 5,i≠j → q j∉convexHull ℝ ({d,p i.castSucc,p i.succ}:Set Pt)
  center : d∈convexHull ℝ (Set.range q)

namespace FiveBlock
variable {V U : Finset Pt} {d : Pt} (F : FiveBlock V U d)

/-- The part of the outer polygon counted by each of the five sectors. -/
def aperture (i : Fin 5) (x : Pt) := 0<sArea F.s (F.p i.succ) (F.q i) x ∧
  0<sArea F.s (F.p i.succ) (F.p i.castSucc) x ∧ 0<sArea F.s (F.q i) (F.p i.castSucc) x

def reverse : FiveBlock V U d where
  s := -F.s
  sign := F.sign.elim (fun e => Or.inr (by rw [e])) (fun e => Or.inl (by rw [e,neg_neg]))
  p := Fin.revPerm.toEmbedding.trans F.p
  q := Fin.revPerm.toEmbedding.trans F.q
  gp := F.gp
  island := F.island
  dc := F.dc
  outer := fun j => F.outer j.rev
  inner := fun j => F.inner j.rev
  base := by
    intro i x xu
    change 0≤sArea (-F.s) (F.p i.castSucc.rev) (F.p i.succ.rev) x
    rw [Fin.rev_succ,Fin.rev_castSucc,signed_reverse]; exact F.base _ _ xu
  tri := by
    intro i
    change F.q i.rev∈convexHull ℝ ({d,F.p i.castSucc.rev,F.p i.succ.rev}:Set Pt)
    rw [Fin.rev_succ,Fin.rev_castSucc,Set.pair_comm]; exact F.tri _
  unique := by
    intro i j diff
    change F.q j.rev∉convexHull ℝ ({d,F.p i.castSucc.rev,F.p i.succ.rev}:Set Pt)
    rw [Fin.rev_succ,Fin.rev_castSucc,Set.pair_comm]
    exact F.unique _ _ (Fin.rev_injective.ne diff)
  center := by
    apply convexHull_mono _ F.center
    rintro _ ⟨i,rfl⟩
    exact ⟨i.rev,congrArg F.q (Fin.rev_rev i)⟩

theorem reverse_aperture (i : Fin 5) (x : Pt) : F.reverse.aperture i x ↔ F.aperture i.rev x := by
  change (0<sArea (-F.s) (F.p i.succ.rev) (F.q i.rev) x ∧ 0<sArea (-F.s) (F.p i.succ.rev) (F.p i.castSucc.rev) x ∧
    0<sArea (-F.s) (F.q i.rev) (F.p i.castSucc.rev) x) ↔ _
  rw [Fin.rev_succ,Fin.rev_castSucc,signed_reverse,signed_reverse,signed_reverse]
  unfold aperture; tauto

theorem strict_base (i : Fin 5) {x : Pt} (xc : x∈core U) : 0<sArea F.s (F.p i.castSucc) (F.p i.succ) x := by
  have nu := (mem_sdiff.mp xc).2
  have p (j) := F.island.1 (mem_filter.mp (F.outer j)).1
  have nz := orientation_nonzero F.gp (p _) (p _) (F.island.1 (mem_sdiff.mp xc).1)
    (F.p.injective.ne i.castSucc_lt_succ.ne) (fun e => nu (e ▸ F.outer _)) (fun e => nu (e ▸ F.outer _))
  apply lt_of_le_of_ne (F.base i x (mem_sdiff.mp xc).1)
  exact (mul_ne_zero (F.sign.elim (fun h => h ▸ one_ne_zero) (fun h => h ▸ neg_ne_zero.mpr one_ne_zero)) nz).symm

theorem triangle_signs (i : Fin 5) :
    0<sArea F.s d (F.p i.castSucc) (F.q i) ∧
    0<sArea F.s (F.p i.castSucc) (F.p i.succ) (F.q i) ∧ 0<sArea F.s (F.p i.succ) d (F.q i) := by
  have du := (mem_sdiff.mp F.dc).1
  have qU := (mem_filter.mp (F.inner i)).1
  have qv := F.island.1 (mem_sdiff.mp qU).1
  have dv := F.island.1 (mem_sdiff.mp du).1
  have pv (j) := F.island.1 (mem_filter.mp (F.outer j)).1
  have d_p (j) : d≠F.p j := fun e => (mem_sdiff.mp du).2 (e ▸ F.outer j)
  have p_q (j) : F.p j≠F.q i := fun e => (mem_sdiff.mp qU).2 (e ▸ F.outer j)
  have dq : d≠F.q i := fun e => (mem_sdiff.mp F.dc).2 (e ▸ F.inner i)
  have nz : F.s≠0 := F.sign.elim (fun h => h ▸ one_ne_zero) (fun h => h ▸ neg_ne_zero.mpr one_ne_zero)
  have pos := (s_cycle F.s d _ _).symm ▸ F.strict_base i du
  have signs := (signed_triangle F.sign pos).mp (F.tri i)
  exact ⟨lt_of_le_of_ne signs.1 (mul_ne_zero nz (orientation_nonzero F.gp dv (pv _) qv (d_p _) dq (p_q _))).symm,
    F.strict_base i qU,lt_of_le_of_ne signs.2.2 (mul_ne_zero nz (orientation_nonzero F.gp (pv _) dv qv
      (d_p _).symm (p_q _) dq)).symm⟩

end FiveBlock
end
end ConvexHoles.Hexagon
