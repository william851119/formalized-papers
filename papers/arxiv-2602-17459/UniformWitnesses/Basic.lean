import SmallVC.UniformWitness
import SmallVC.PolynomialStar

namespace UniformWitnesses

open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

abbrev Uniform := @SmallVC.Uniform V
abbrev Missing := @SmallVC.Missing V _
abbrev UniformWitness := @SmallVC.UniformWitness V _
abbrev star [Fintype V] := @SmallVC.Polynomial.fullStar V _ _

def modelBound (d : ℕ) : ℕ := ∑ k ∈ range (d+2), k.factorial*(d+1)^k

/-- The four conclusions of the Modeling Lemma, together with its ground set. -/
structure Model (F : Finset (Finset V)) (W : Finset V → Finset V) (B : Finset V) (d s : ℕ) where
  cores : Finset (Finset V)
  small : ∀ A∈cores, A.card ≤ d+1-s
  away : ∀ A∈cores, Disjoint A B
  intersects : ∀ A∈cores, ∀ A'∈cores, (A∩A').Nonempty
  covers : ∀ X∈F, W X=B → ∃ A∈cores, A⊆X
  hits : ∀ X∈F, B⊆X → ∀ A∈cores, (A∩X).Nonempty
  bounded : cores.card ≤ modelBound d

def fiber (F cores : Finset (Finset V)) (B : Finset V) : Finset (Finset V) :=
  F.filter fun X => ∃ A∈cores, A∪B⊆X

structure System (V : Type*) [DecidableEq V] (d s : ℕ) where
  F : Finset (Finset V)
  W : Finset V → Finset V
  uniform : Uniform F (d+1)
  witness : ∀ X∈F, Missing F X (W X) ∧ (W X).card=s
  model : ∀ B, Model F W B d s
  center : Finset V → V
  center_spec : ∀ B, (∃ x, {x}∈(model B).cores) → {center B}∈(model B).cores

namespace System
variable {d s : ℕ} (M : System V d s)

def witnesses := M.F.image M.W
def B1 := M.witnesses.filter fun B => ∃ x, {x}∈(M.model B).cores
def large := M.witnesses \ M.B1
def members (B : Finset V) := fiber M.F (M.model B).cores B
def F1 := M.B1.biUnion M.members
def Flarge := M.large.biUnion M.members
def images (B : Finset V) := (M.members B).image (fun X => X.erase (M.center B))
def E := M.B1.biUnion M.images
def pairs := (M.B1 ×ˢ M.B1).filter fun p =>
  M.center p.1≠M.center p.2 ∧ M.center p.1∉p.2 ∧ M.center p.2∉p.1
def forbidden [Fintype V] (B D : Finset V) :=
  ((univ : Finset V).powersetCard d).filter fun T =>
    B∪D⊆T ∧ M.center B∉T ∧ M.center D∉T
def U [Fintype V] := M.pairs.biUnion fun p => M.forbidden p.1 p.2

theorem mem_B1 {B : Finset V} : B∈M.B1 ↔ B∈M.witnesses ∧ ∃ x,{x}∈(M.model B).cores :=
  mem_filter

theorem witness_card {B : Finset V} (hB : B∈M.witnesses) : B.card=s := by
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hB
  exact (M.witness X hX).2

theorem singleton_mem {B : Finset V} (hB : B∈M.B1) : {M.center B}∈(M.model B).cores :=
  M.center_spec B (mem_filter.mp hB).2

theorem center_notMem {B : Finset V} (hB : B∈M.B1) : M.center B∉B :=
  disjoint_singleton_left.mp ((M.model B).away _ (M.singleton_mem hB))

theorem center_mem {B X : Finset V} (hB : B∈M.B1) (hX : X∈M.F) (sub : B⊆X) :
    M.center B∈X := by
  obtain ⟨a,ha⟩ := (M.model B).hits X hX sub _ (M.singleton_mem hB)
  obtain ⟨ha,hX'⟩ := mem_inter.mp ha
  exact mem_singleton.mp ha ▸ hX'

theorem assigned_mem {X : Finset V} (hX : X∈M.F) : X∈M.members (M.W X) := by
  obtain ⟨A,hA,sub⟩ := (M.model (M.W X)).covers X hX rfl
  exact mem_filter.mpr ⟨hX,A,hA,union_subset sub (M.witness X hX).1.1⟩

theorem family_union : M.F=M.F1∪M.Flarge := by
  ext X
  constructor
  · intro hX
    have hw : M.W X∈M.witnesses := mem_image_of_mem _ hX
    by_cases h : M.W X∈M.B1
    · exact mem_union_left _ (mem_biUnion.mpr ⟨M.W X,h,M.assigned_mem hX⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨M.W X,mem_sdiff.mpr ⟨hw,h⟩,M.assigned_mem hX⟩)
  · intro h
    rcases mem_union.mp h with h|h <;> obtain ⟨B,_,hm⟩ := mem_biUnion.mp h <;>
      exact (mem_filter.mp hm).1

end System
end
end UniformWitnesses
