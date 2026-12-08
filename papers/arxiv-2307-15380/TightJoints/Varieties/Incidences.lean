import TightJoints.Varieties.Clock
import TightJoints.Varieties.Joints

namespace TightJoints.Varieties
open Curves Module Finset
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] {d : ℕ}

/-- The incidences carrying local conditions. A variety need only include
marked points used by the chosen edge distributions. -/
structure Incidences (V : L→Variety K d) (P : Type*) where
  point : P→Point d K
  distinct : Function.Injective point
  sites : L→Finset P
  onVariety : ∀ l,∀ p∈sites l,(V l).On (point p)

namespace Incidences
variable {V : L→Variety K d} (C : Incidences V P)

def localSites (l : L) : Sites (V l) (C.sites l) :=
  ⟨fun p => C.point p.val,C.distinct.comp Subtype.val_injective,fun p => C.onVariety l p.val p.property⟩

def count (tag : P→ℕ) (a : P→ℤ) (n : ℕ) (p : P) (l : L) : ℕ := by
  classical
  exact if h : p∈C.sites l then
    (C.localSites l).assigned (fun q => tag q.val) (fun q => a q.val) n ⟨p,h⟩ else 0

theorem count_at (tag : P→ℕ) (a : P→ℤ) (n : ℕ) (p : P) (l : L) (hp : p∈C.sites l) :
    C.count tag a n p l = (C.localSites l).assigned (fun q => tag q.val) (fun q => a q.val) n ⟨p,hp⟩ := by
  classical
  simp only [count,dif_pos hp]

theorem capacity [Fintype P] (tag : P→ℕ) (inj : Function.Injective tag) (a : P→ℤ) (n : ℕ) (l : L) :
    (∑ p,C.count tag a n p l) ≤ (V l).dimension n := by
  classical
  by_cases nonempty : (C.sites l).Nonempty
  · letI : Nonempty (C.sites l) := nonempty.to_subtype
    have eq := (C.localSites l).assigned_total (fun q => tag q.val)
      (inj.comp Subtype.val_injective) (fun q => a q.val) n
    rw [←eq]
    let g (p : P) := C.count tag a n p l
    change ∑ p,g p ≤ _
    have same : ∑p,g p=∑p∈C.sites l,g p := (sum_subset (subset_univ _) (fun p _ out => by simp [g,count,out])).symm
    rw [same,←(C.sites l).sum_coe_sort g]
    exact (sum_congr rfl (fun q _ => C.count_at tag a n q.val l q.prop)).le
  · have zero (p : P) : p∉C.sites l := fun h => nonempty ⟨p,h⟩
    simp [count,zero]

end Incidences
end
end TightJoints.Varieties
