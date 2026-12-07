import SmallVC.Basic
import Mathlib.Combinatorics.SetFamily.Shadow
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace SmallVC
open Finset
open scoped Classical FinsetFamily
noncomputable section
variable {α : Type*} [DecidableEq α]

def linkX (F : Finset (Finset α)) (B : Finset α → Finset α) (v : α) :=
  (F.filter (fun A => v ∈ B A)).image (fun A => A.erase v)

def linkY (F : Finset (Finset α)) (B : Finset α → Finset α) (v : α) :=
  (F.filter (fun A => v ∈ A \ B A)).image (fun A => A.erase v)

private theorem erase_injOn {G : Finset (Finset α)} {v : α}
    (all : ∀ A ∈ G, v ∈ A) : Set.InjOn (fun A : Finset α => A.erase v) G := by
  intro A hA D hD eq
  simpa only [insert_erase (all _ hA),insert_erase (all _ hD)] using congrArg (insert v) eq

theorem card_linkX {F : Finset (Finset α)} {B : Finset α → Finset α}
    (inside : ∀ A ∈ F, B A ⊆ A) (v : α) :
    (linkX F B v).card = (F.filter (fun A => v ∈ B A)).card := by
  apply card_image_of_injOn (erase_injOn ?_)
  intro A hA
  obtain ⟨hf,hv⟩ := mem_filter.mp hA
  exact inside A hf hv

theorem card_linkY (F : Finset (Finset α)) (B : Finset α → Finset α) (v : α) :
    (linkY F B v).card = (F.filter (fun A => v ∈ A \ B A)).card := by
  apply card_image_of_injOn (erase_injOn ?_)
  exact fun A hA => (mem_sdiff.mp (mem_filter.mp hA).2).1

theorem uniform_linkX {F : Finset (Finset α)} {B : Finset α → Finset α} {d : ℕ}
    (uniform : Uniform F (d+1)) (inside : ∀ A ∈ F, B A ⊆ A) (v : α) :
    Uniform (linkX F B v) d := by
  intro A hA
  obtain ⟨D,hD,rfl⟩ := mem_image.mp hA
  obtain ⟨hf,hv⟩ := mem_filter.mp hD
  rw [card_erase_of_mem (inside D hf hv),uniform D hf]
  omega

theorem uniform_linkY {F : Finset (Finset α)} {B : Finset α → Finset α} {d : ℕ}
    (uniform : Uniform F (d+1)) (v : α) : Uniform (linkY F B v) d := by
  intro A hA
  obtain ⟨D,hD,rfl⟩ := mem_image.mp hA
  obtain ⟨hf,hv⟩ := mem_filter.mp hD
  rw [card_erase_of_mem (mem_sdiff.mp hv).1,uniform D hf]
  omega

theorem missing_linkX {F : Finset (Finset α)} {B : Finset α → Finset α}
    (missing : ∀ A ∈ F, Missing F A (B A)) (v : α) :
    ∀ A ∈ linkX F B v, ∃ C, Missing (linkX F B v) A C := by
  intro A hA
  obtain ⟨D,hD,rfl⟩ := mem_image.mp hA
  obtain ⟨df,vd⟩ := mem_filter.mp hD
  have m := missing D df
  refine ⟨(B D).erase v,erase_subset_erase v m.1,?_⟩
  intro X hx eq
  obtain ⟨E,hE,rfl⟩ := mem_image.mp hx
  obtain ⟨ef,ve⟩ := mem_filter.mp hE
  apply m.2 E ef
  ext z
  by_cases zv : z=v
  · subst z
    simp [vd,m.1 vd,(missing E ef).1 ve]
  · simpa only [mem_inter,mem_erase,ne_eq,zv,not_false_eq_true,true_and] using
      (Finset.ext_iff.mp eq z)

/-- Claim 3.3, the VC-dimension assertion for the witness side of the link. -/
theorem claim3_3_vc {F : Finset (Finset α)} {B : Finset α → Finset α} {d : ℕ}
    (pos : 0 < d) (uniform : Uniform F (d+1))
    (missing : ∀ A ∈ F, Missing F A (B A)) (v : α) :
    (linkX F B v).vcDim ≤ d-1 := by
  apply (vcDim_le_iff (d := d-1) ?_).mpr (missing_linkX missing v)
  rw [Nat.sub_add_cancel pos]
  exact uniform_linkX uniform (fun A ha => (missing A ha).1) v

theorem linkX_avoids {F : Finset (Finset α)} {B : Finset α → Finset α}
    {v : α} {A : Finset α} (h : A ∈ linkX F B v) : v ∉ A := by
  obtain ⟨X,_,rfl⟩ := mem_image.mp h
  exact notMem_erase _ _

theorem linkY_avoids {F : Finset (Finset α)} {B : Finset α → Finset α}
    {v : α} {A : Finset α} (h : A ∈ linkY F B v) : v ∉ A := by
  obtain ⟨X,_,rfl⟩ := mem_image.mp h
  exact notMem_erase _ _

/-- A full witness through v contributes a private (d−1)-face off v. -/
def fullLinkWitness (F : Finset (Finset α)) (B : Finset α → Finset α) (v : α) (d : ℕ) :=
  (F.filter (fun A => v ∈ B A ∧ (B A).card=d)).image (fun A => (B A).erase v)

theorem card_fullLinkWitness {F : Finset (Finset α)} {B : Finset α → Finset α} {d : ℕ}
    (uniform : Uniform F (d+1)) (missing : ∀ A ∈ F, Missing F A (B A)) (v : α) :
    (fullLinkWitness F B v d).card = (F.filter (fun A => v ∈ B A ∧ (B A).card=d)).card := by
  apply card_image_of_injOn
  intro A ha X hx eq
  obtain ⟨af,va,sz⟩ := mem_filter.mp ha
  obtain ⟨xf,vx,_⟩ := mem_filter.mp hx
  have beq : B A = B X := by
    simpa only [insert_erase va,insert_erase vx] using congrArg (insert v) eq
  exact (missing A af).unique_superset uniform af xf sz (beq.symm ▸ (missing X xf).1)

theorem shadow_linkY_disjoint {F : Finset (Finset α)} {B : Finset α → Finset α} {d : ℕ}
    (uniform : Uniform F (d+1)) (missing : ∀ A ∈ F, Missing F A (B A)) (v : α) :
    Disjoint (∂ (linkY F B v)) (fullLinkWitness F B v d) := by
  apply disjoint_left.mpr
  intro T st ft
  obtain ⟨A,ha,rfl⟩ := mem_image.mp ft
  obtain ⟨af,va,sz⟩ := mem_filter.mp ha
  obtain ⟨Y,hy,sub⟩ := exists_subset_of_mem_shadow st
  obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨xf,vx⟩ := mem_filter.mp hx
  have holds : B A ⊆ X := by
    intro z hz
    by_cases eq : z=v
    · exact eq ▸ (mem_sdiff.mp vx).1
    · exact mem_of_mem_erase (sub (mem_erase.mpr ⟨eq,hz⟩))
  have eq := (missing A af).unique_superset uniform af xf sz holds
  exact (mem_sdiff.mp vx).2 (eq ▸ va)

end
end SmallVC
