import KKEntropy.LinearFamilies
import KKEntropy.Sample

namespace KKEntropy.LinearSystem
open Finset Submodule Module
open scoped Classical
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable [Fintype K] [Fintype V]
local notation "F" => system (K:=K) (V:=V)

@[reducible] private def allSubspaces : Fintype (Submodule K V) :=
  Fintype.ofInjective (fun S : Submodule K V => (S:Set V).toFinset)
    (fun _ _ eq => SetLike.coe_injective (by simpa using congrArg (fun S : Finset V => (S:Set V)) eq))

def subspaceShadow (A : Finset (Submodule K V)) (k : ℕ) : Finset (Submodule K V) :=
  letI := allSubspaces (K:=K) (V:=V)
  univ.filter fun T => finrank K T=k ∧ ∃ S∈A, T≤S

omit [FiniteDimensional K V] [Fintype K] in
@[simp] theorem mem_subspaceShadow {A : Finset (Submodule K V)} {k : ℕ} {T : Submodule K V} :
    T∈subspaceShadow A k ↔ finrank K T=k ∧ ∃ S∈A,T≤S := by
  simp [subspaceShadow]

/-- A basis of a codimension-one subspace extends by one nonzero vector. -/
theorem extend_one {k : ℕ} {S T : Submodule K V} (ts : T≤S) (tc : finrank K T=k)
    (sc : finrank K S=k+1) {w : Fin k → Nonzero V}
    (basis : w∈(F (k+1)).tuples (points T) k) :
    ∃ u∈(F (k+1)).tuples (points S) (k+1), initial (Nat.le_succ k) u=w := by
  have diff : ¬ S≤T := fun st => by have eq := le_antisymm st ts; rw [eq,tc] at sc; omega
  obtain ⟨v,hv,hn⟩ := Set.not_subset.mp (show ¬(S:Set V)⊆T from diff)
  let x : Nonzero V := ⟨v,fun z => hn (z ▸ T.zero_mem)⟩
  let u : Fin (k+1) → Nonzero V := Fin.snoc w x
  have gen := span_eq_of_tuple tc basis
  have ugen : generated K (bag u)=T ⊔ span K {v} := by rw [show u=Fin.snoc w x from rfl,bag_snoc,generated_cons,gen]
  refine ⟨u,tuple_iff.mpr ⟨?_,?_⟩,?_⟩
  · rw [ugen]
    exact sup_le ts (span_le.mpr (Set.singleton_subset_iff.mpr hv))
  · rw [ugen,Submodule.finrank_sup_span_singleton hn,tc]
  · funext i
    change Fin.snoc (α:=fun _ : Fin (k+1) => Nonzero V) w x i.castSucc = w i
    simp

/-- The image of all ordered bases under last-coordinate deletion is exactly
the union of the ordered bases of the subspace shadow. -/
theorem shadow_eq (A : Finset (Submodule K V)) (k : ℕ) (uniform : ∀ S∈A, finrank K S=k+1) :
    (F (k+1)).shadow (blocks A) (Nat.le_succ k)=basisUnion (subspaceShadow A k) (k+1) k := by
  classical
  ext w
  constructor
  · intro hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    rw [family_eq] at hu
    obtain ⟨S,hs,hu⟩ := mem_biUnion.mp hu
    have hw := (F (k+1)).prefix_mem (Nat.le_succ k) hu
    obtain ⟨le,sz⟩ := tuple_iff.mp hw
    exact mem_biUnion.mpr ⟨_,mem_subspaceShadow.mpr ⟨sz,S,hs,le⟩,tuple_iff.mpr ⟨le_rfl,sz⟩⟩
  · intro h
    obtain ⟨T,ht,b⟩ := mem_biUnion.mp h
    obtain ⟨tc,S,hs,ts⟩ := mem_subspaceShadow.mp ht
    obtain ⟨u,hu,eq⟩ := extend_one ts tc (uniform _ hs) b
    exact mem_image.mpr ⟨u,(family_eq A (k+1)).symm ▸ mem_biUnion.mpr ⟨S,hs,hu⟩,eq⟩

end
end KKEntropy.LinearSystem
