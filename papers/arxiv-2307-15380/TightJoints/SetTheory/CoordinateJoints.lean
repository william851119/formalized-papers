import TightJoints.SetTheory.CoordinateFlat
import TightJoints.SetTheory.FiniteGround
import TightJoints.Varieties.Joints

namespace TightJoints.SetTheory.FlatModel
open Curves Varieties Finset Module
open scoped Classical
noncomputable section
variable {V K : Type*} [Field K] {r : ℕ} {k m : Fin r→ℕ}
    {A : Finset (Finset V)} {F : Fin r→Finset (Finset V)} (M : FlatModel K k m A F)

abbrev Label (F : Fin r→Finset (Finset V)) := (i : Fin r) × ↥(F i)
def algebraic (l : Label F) : Variety K (dimension k m) :=
  Coordinate.flatVariety (M.flat l.1 l.2) (M.flat_nonempty l.1 l.2) (M.flat_dim l.1 l.2)

@[simp] theorem algebraic_degree (l : Label F) : (M.algebraic l).degree=1 := rfl
@[simp] theorem algebraic_dim (l : Label F) : (M.algebraic l).dim=k l.1 := rfl

theorem algebraic_injective (i : Fin r) (proper : k i<dimension k m) :
    Function.Injective (fun E : F i => M.algebraic ⟨i,E⟩) := by
  intro E E' eq
  apply M.flat_injective i proper
  ext p
  exact (Coordinate.flatVariety_on ..).symm.trans ((iff_of_eq (congrArg (fun W : Variety K _ => W.On p) eq)).trans
    (Coordinate.flatVariety_on ..))

def label (P : A) (a : Slot m) : Label F := ⟨a.1,M.pick P a⟩
def marks (P : A) := univ.image (M.label P)

def slotEquiv (P : A) : Slot m ≃ M.marks P :=
  Equiv.ofBijective (fun a => ⟨M.label P a,mem_image_of_mem _ (mem_univ a)⟩)
    ⟨fun _ _ e => M.pick_injective P (congrArg Subtype.val e),fun l => by
      obtain ⟨a,_,h⟩ := mem_image.mp l.property
      exact ⟨a,Subtype.ext h⟩⟩

def blocks (P : A) : ((a : Slot m) × Fin (k a.1)) ≃ ((l : M.marks P) × Fin (M.algebraic l.val).dim) :=
  Equiv.sigmaCongr (M.slotEquiv P) fun _ => Equiv.refl _

/-- Projected joint sets give joints of actual affine varieties. The
degree, tangent space and smoothness all come from their defining ideals. -/
theorem algebraic_joint (P : A) : IsJoint M.algebraic (M.point P) (M.marks P) := by
  refine ⟨(M.basis P).reindex (M.blocks P),?_⟩
  intro l
  obtain ⟨a,rfl⟩ := (M.slotEquiv P).surjective l
  have h : (M.algebraic (M.label P a)).On (M.point P) :=
    (Coordinate.flatVariety_on ..).mpr (M.incident P a)
  refine ⟨h,Coordinate.flatVariety_smooth _ _ _ _ h,?_⟩
  intro j
  change _∈(M.algebraic (M.label P a)).tangent (M.point P)
  have tangent : (M.algebraic (M.label P a)).tangent (M.point P)=(M.flat a.1 (M.pick P a)).direction :=
    Coordinate.flatVariety_tangent _ _ _ _ h
  rw [tangent,Basis.reindex_apply]
  have eq : M.blocks P ⟨a,j⟩=⟨M.slotEquiv P a,j⟩ := rfl
  rw [←eq,Equiv.symm_apply_apply]
  exact M.basis_mem P a j

theorem color_count (P : A) (i : Fin r) : ((M.marks P).filter (fun l => l.1=i)).card=m i := by
  let f (j : Fin (m i)) := M.label P ⟨i,j⟩
  have seteq : (M.marks P).filter (fun l => l.1=i)=univ.image f := by
    ext l
    constructor
    · intro mem
      obtain ⟨u,_,rfl⟩ := mem_image.mp (mem_filter.mp mem).1
      obtain ⟨j,n⟩ := u
      obtain rfl : j=i := (mem_filter.mp mem).2
      exact mem_image_of_mem _ (mem_univ n)
    · intro mem
      obtain ⟨j,_,rfl⟩ := mem_image.mp mem
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ (⟨i,j⟩ : Slot m)),rfl⟩
  rw [seteq,card_image_of_injective,card_univ,Fintype.card_fin]
  intro a b eq
  have h : (⟨i,a⟩ : Slot m)=⟨i,b⟩ := M.pick_injective P eq
  simpa using h

end
end TightJoints.SetTheory.FlatModel
