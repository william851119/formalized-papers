import HypergraphJoints.RankBoundary
import HypergraphJoints.AxisGeometry

namespace HypergraphJoints.Pattern
open Finset Function
open scoped Classical
noncomputable section

/-- The printed rank equality on every flat, including untouched ones.
The formulation retains all joints of the given flat families. -/
def PrintedRankConservation : Prop :=
  ∀{d r : ℕ} (H : Pattern d r) (P : Type) [Fintype P] (L : Fin r→Type) [∀i,Fintype (L i)]
    (C : Configuration ℚ H P L), (∀x,H.IsJoint L C.flat x → ∃p,C.point p=x) →
    ∀(tag : P→ℕ), Injective tag → ∀(a : P→ℤ), (∀p,0≤a p) → ∀n>0, ∀i l,
      (∑p,C.rankCount tag a n p i l)=(n+H.dim i).choose (H.dim i)

/-- Lemma 4.8 before the nonemptiness hypothesis needed for detection. -/
def PrintedAmbientDimension : Prop :=
  ∀{d r : ℕ} (H : Pattern d r) (P : Type) [Fintype P] (L : Fin r→Type) [∀i,Fintype (L i)]
    (C : Configuration ℚ H P L), (∀x,H.IsJoint L C.flat x → ∃p,C.point p=x) →
    ∀(T : P→H.Tuple L) (forms : ∀p,H.Forms L C.flat (C.point p) (T p))
      (tag : P→ℕ), Injective tag → ∀(a : P→ℤ), (∀p,0≤a p) → ∀n>0,
      (n+d).choose d≤∑p,(C.surviving T forms tag a n p).card

private def axes : Axis.Axes 2 2 :=
  ⟨fun i=>{i},fun _=>singleton_nonempty _,fun _=>by simp⟩
private abbrev Labels (i : Fin 2) := Fin (if i=0 then 1 else 0)
private def singleFlat : Configuration ℚ axes.pattern Empty Labels where
  point := Empty.elim
  point_injective := fun p=>p.elim
  flat i _ := coordinateFlat ℚ {i}
  flat_nonempty i _ := ⟨0,(coordinateSpace ℚ {i}).zero_mem⟩
  flat_dimension i _ := by
    rw [Submodule.toAffineSubspace_direction,coordinate_finrank]
    rfl
  joint p := p.elim

private theorem complete (x : Space ℚ 2) (h : axes.pattern.IsJoint Labels singleFlat.flat x) :
    ∃p,singleFlat.point p=x := by
  obtain ⟨T,_⟩:=h
  have y := T ⟨1,default⟩
  have no : (1 : Fin 2)≠0 := by decide
  exact (Fin.elim0 (by simpa only [Labels,if_neg no] using y) : ∃p,singleFlat.point p=x)

theorem not_printedRankConservation : ¬PrintedRankConservation := by
  intro all
  have rank := all axes.pattern Empty Labels singleFlat complete (fun _=>0) (fun p=>p.elim)
    (fun _=>0) (fun _=>le_rfl) 1 Nat.zero_lt_one 0 (⟨0,by simp⟩ : Labels 0)
  have pos := Nat.choose_pos (Nat.le_add_left (axes.pattern.dim 0) 1)
  exact pos.ne' (by simpa only [Fintype.sum_empty] using rank.symm)

theorem not_printedAmbientDimension : ¬PrintedAmbientDimension := by
  intro all
  have count := all axes.pattern Empty Labels singleFlat complete (fun p=>p.elim) (fun p=>p.elim)
    (fun _=>0) (fun p=>p.elim) (fun _=>0) (fun _=>le_rfl) 1 Nat.zero_lt_one
  simpa only [Fintype.sum_empty] using (Nat.not_le_of_gt (by decide : 0<(1+2).choose 2)) count

end
end HypergraphJoints.Pattern
