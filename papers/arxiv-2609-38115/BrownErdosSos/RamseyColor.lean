import BrownErdosSos.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Nat.Choose.Basic

namespace BrownErdosSos.Ramsey
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

def parameter (r k : ℕ) := r*(k+1)
def quota (r k : ℕ) := (parameter r k).choose r - (k-1)
def sets (V : Type*) [Fintype V] (r : ℕ) := (univ : Finset V).powersetCard r

def Valid (r p q : ℕ) (χ : Finset V→ℕ) : Prop :=
  ∀S : Finset V,S.card=p → q≤((S.powersetCard r).image χ).card

def colors (r : ℕ) (χ : Finset V→ℕ) := ((sets V r).image χ).card

/-- The minimum number of colors in a labelled coloring of the complete r-graph. -/
def ES (r n p q : ℕ) := sInf {m : ℕ | ∃χ : Finset (Fin n)→ℕ, Valid r p q χ ∧ colors r χ=m}

theorem sets_card (V : Type*) [Fintype V] (r : ℕ) : (sets V r).card=(Fintype.card V).choose r := by
  simp [sets,card_powersetCard]

def code (V : Type*) [Fintype V] (v : Finset V) : ℕ := (Fintype.equivFin (Finset V) v).val

theorem code_injective (V : Type*) [Fintype V] : Function.Injective (code V) :=
  fun _ _ h=>(Fintype.equivFin (Finset V)).injective (Fin.ext h)

theorem ES_le {r n p q : ℕ} {χ : Finset (Fin n)→ℕ} (ok : Valid r p q χ) :
    ES r n p q ≤ colors r χ := Nat.sInf_le ⟨χ,ok,rfl⟩

theorem ES_attained {r n p q : ℕ} (bound : q≤p.choose r) :
    ∃χ : Finset (Fin n)→ℕ, Valid r p q χ ∧ colors r χ=ES r n p q := by
  have existsColor : ∃χ : Finset (Fin n)→ℕ,Valid r p q χ := by
    refine ⟨code _,fun S size=>?_⟩
    rw [card_image_of_injective _ (code_injective _),card_powersetCard,size]
    exact bound
  obtain ⟨χ,h⟩ := existsColor
  exact Nat.sInf_mem (s:={m : ℕ | ∃f : Finset (Fin n)→ℕ,Valid r p q f ∧ colors r f=m})
    ⟨_,χ,h,rfl⟩

theorem extend_set {W : Type*} [Fintype W] (S : Finset W) {r : ℕ}
    (small : S.card≤r) (room : r≤Fintype.card W) :
    ∃Q : Finset W,S⊆Q ∧ Q.card=r := by
  classical
  have fit : r-S.card≤(univ\S).card := by rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega
  obtain ⟨T,sub,tc⟩ := exists_subset_card_eq fit
  have dis : Disjoint S T := disjoint_left.mpr fun i si ti=>(mem_sdiff.mp (sub ti)).2 si
  exact ⟨S∪T,subset_union_left,by rw [card_union_of_disjoint dis,tc]; omega⟩

def repetitions {X C : Type*} (S : Finset X) (χ : X→C) := S.card-(S.image χ).card

omit [Fintype V] in
theorem quota_iff {r k : ℕ} {S : Finset V} (sp : S.card=parameter r k) (χ : Finset V→ℕ) :
    quota r k≤((S.powersetCard r).image χ).card ↔ repetitions (S.powersetCard r) χ≤k-1 := by
  have eq : repetitions (S.powersetCard r) χ = (S.powersetCard r).card-((S.powersetCard r).image χ).card := by
    unfold repetitions
    congr!
  rw [eq,card_powersetCard,sp,quota]
  omega

end
end BrownErdosSos.Ramsey
