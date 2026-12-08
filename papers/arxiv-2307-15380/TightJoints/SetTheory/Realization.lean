import TightJoints.SetTheory.FlatSeparation
import TightJoints.SetTheory.Transverse

namespace TightJoints.SetTheory
open Finset Module Polynomial Projected
open scoped Classical Polynomial
noncomputable section
variable {V K : Type*} [Field K] [DecidableEq V] {r : ℕ} {k m : Fin r→ℕ} {δ : ℕ}
    {A : Finset (Finset V)} {F : Fin r→Finset (Finset V)}

private theorem slot_card (k m : Fin r→ℕ) :
    Fintype.card ((a : Slot m) × Fin (k a.1))=dimension k m := by
  simp [Slot,Fintype.card_sigma,dimension,Fintype.sum_sigma,Nat.mul_comm]

/-- The affine realization after general projection. Each joint is the
evaluation of the monic polynomial for its original hyperplanes, and the
chosen deleted factors give its transverse tangent basis. -/
theorem realize_nodes {e : V ↪ K} (N : Nodes e (dimension k m)) (hd : 0<dimension k m)
    (hk : ∀i,0<k i) (hm : ∀i,0<m i) (sys : JointSystem k m δ A F) :
    Nonempty (FlatModel K k m A F) := by
  classical
  let d := dimension k m
  let n := d+δ
  let T := (a : Slot m) × Fin (k a.1)
  have count : Fintype.card T=d := slot_card k m
  let τ := Fintype.equivFinOfCardEq count
  have k_le (i) : k i≤d := (Nat.le_mul_of_pos_right _ (hm i)).trans
    (single_le_sum (f:=fun i => k i*m i) (fun _ _ => Nat.zero_le _) (mem_univ i))
  have face (i) (E : F i) : n-E.val.card=k i := by
    have lu := sys.1 i E E.property
    change E.val.card=n-k i at lu
    have := k_le i
    dsimp only [n] at *
    omega
  let chosen (P : A) := (sys.2 P.val P.property).2.choose
  have spec (P : A) := (sys.2 P.val P.property).2.choose_spec
  let block (P : A) (a : Slot m) := P.val\chosen P a
  have block_size (P : A) (a : Slot m) : (block P a).card=k a.1 := ((spec P).1 a).2.2
  have dis (P : A) {a b : Slot m} (ne : a≠b) : Disjoint (block P a) (block P b) := (spec P).2 ne
  let idx (P : A) (a : Slot m) : Fin (k a.1) ≃ ↥(block P a) :=
    (Fintype.equivFinOfCardEq (show Fintype.card ↥(block P a)=k a.1 by simpa using block_size P a)).symm
  let lab (P : A) (z : T) : V := (idx P z.1 z.2).val
  have lab_mem (P : A) (z : T) : lab P z∈block P z.1 := (idx P z.1 z.2).property
  have lab_inj (P : A) : Function.Injective (lab P) := by
    rintro ⟨a,i⟩ ⟨b,j⟩ eq
    have ab : a=b := by
      by_contra ne
      exact disjoint_left.mp (dis P ne) (lab_mem P ⟨a,i⟩) (eq ▸ lab_mem P ⟨b,j⟩)
    subst b
    obtain rfl : i=j := (idx P a).injective (Subtype.ext eq)
    rfl
  let core (P : A) := univ.image (lab P)
  have sub (P : A) : core P⊆P.val := by
    intro x h
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    exact (mem_sdiff.mp (lab_mem P z)).1
  let coords (P : A) : T ≃ ↥(core P) := Equiv.ofBijective
    (fun z => ⟨lab P z,mem_image_of_mem _ (mem_univ z)⟩)
    ⟨fun _ _ eq => lab_inj P (congrArg Subtype.val eq),fun x => by
      obtain ⟨z,_,hz⟩ := mem_image.mp x.property
      exact ⟨z,Subtype.ext hz⟩⟩
  let vec (P : A) (z : T) (j : Fin d) := (vertex e (P.val.erase (lab P z))).eval (N.node j)
  have li (P : A) : LinearIndependent K (vec P) := by
    have base := projected_independent N P.val (core P) (sub P) (τ.symm.trans (coords P))
    have label (z : T) : ((coords P) z).val=lab P z := rfl
    simpa only [Function.comp_def,Equiv.trans_apply,Equiv.symm_apply_apply,label,vec] using base.comp τ τ.injective
  let b (P : A) := basisOfLinearIndependentOfCardEqFinrank' (vec P) (li P) (show
    Fintype.card T=finrank K (Fin d→K) by simpa using count)
  let pick (P : A) (a : Slot m) : F a.1 := ⟨chosen P a,((spec P).1 a).1⟩
  refine ⟨{
    point := fun P j => (vertex e P.val).eval (N.node j)
    distinct := fun P Q eq => Subtype.ext (N.separates ⟨0,hd⟩ (congrFun eq ⟨0,hd⟩))
    flat := fun _ E => vertexFlat (r:=n) N E.val
    flat_nonempty := fun i E => ⟨_,AffineSubspace.self_mem_mk' ..⟩
    flat_dim := fun i E => (flat_dimension N E.val hd (face i E ▸ k_le i)).trans (face i E)
    flat_injective := fun i lt E F eq => Subtype.ext (Projected.flat_injective N
      ((sys.1 i E E.property).trans (sys.1 i F F.property).symm) (face i E ▸ lt) eq)
    pick := pick
    pick_injective := ?_
    incident := fun P a => point_mem_flat N (sys.2 P.val P.property).1 ((spec P).1 a).2.1
    basis := b
    basis_mem := ?_ }⟩
  · intro P a z eq
    by_contra ne
    have same : chosen P a=chosen P z := congrArg (fun v : Σ i, ↥(F i) => v.2.val) eq
    have bx : block P a=block P z := congrArg (fun B => P.val\B) same
    have empty := dis P ne
    rw [bx,disjoint_self] at empty
    have := block_size P z
    rw [empty] at this
    change 0=k z.1 at this
    exact (hk z.1).ne' this.symm
  · intro P a j
    change b P ⟨a,j⟩∈(vertexFlat (r:=n) N (chosen P a)).direction
    simp only [b,coe_basisOfLinearIndependentOfCardEqFinrank']
    exact deletion_mem_direction N (sys.2 P.val P.property).1 ((spec P).1 a).2.1 (lab_mem P ⟨a,j⟩)

/-- The finitely many parameters needed for the construction exist over
every sufficiently large field. -/
theorem realize_large [Fintype V] (large : Fin (fieldSize (Fintype.card V) (dimension k m)) ↪ K)
    (hd : 0<dimension k m) (hk : ∀i,0<k i) (hm : ∀i,0<m i) (sys : JointSystem k m δ A F) :
    Nonempty (FlatModel K k m A F) :=
  realize_nodes (nodes large).2 hd hk hm sys

end
end TightJoints.SetTheory
