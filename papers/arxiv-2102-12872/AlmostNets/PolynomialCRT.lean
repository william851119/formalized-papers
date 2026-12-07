import AlmostNets.RadixResidues
import AlmostNets.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.BigOperators

namespace AlmostNets
open Polynomial
open scoped Classical
noncomputable section
variable {q t d : ℕ} [Fact q.Prime]

def radicalPoint (p : Fin d → Radix q t) (f : Poly q) : Point d := fun i => (p i).coordinate f

theorem radicalPoint_mem (p : Fin d → Radix q t) (f : Poly q) : HalfOpenCube (radicalPoint p f) :=
  fun i => (p i).coordinate_mem f

theorem radicalPoint_injective (p : Fin d → Radix q t) (hd : 0<d) :
    Function.Injective (radicalPoint p) := fun _ _ h =>
  (p ⟨0,hd⟩).coordinate_injective (congrFun h ⟨0,hd⟩)

variable (p : Fin d → Radix q t) (k : Fin d → ℕ)

def modulus : Poly q := ∏ i, (p i).polynomial^(k i)

def canonicalLevel (t : ℕ) (k : Fin d → ℕ) := ∑ i,t*k i

theorem modulus_ne_zero : modulus p k ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (p i).nonzero

theorem modulus_natDegree : (modulus p k).natDegree=canonicalLevel t k := by
  rw [modulus,natDegree_prod _ _ (fun i _ => pow_ne_zero _ (p i).nonzero)]
  simp only [canonicalLevel,natDegree_pow,Radix.degree_eq,Nat.mul_comm]

abbrev BlockAddresses (q t : ℕ) (k : Fin d → ℕ) := ∀ i, Fin ((q^t)^(k i))

def cellAddress (f : Poly q) : BlockAddresses q t k := fun i => ⟨(p i).blockPrefix _ f,(p i).prefix_lt _ f⟩

def CoprimeRadices (p : Fin d → Radix q t) := Pairwise fun i j => IsCoprime (p i).polynomial (p j).polynomial

theorem cellAddress_eq_iff (hp : CoprimeRadices p) (f g : Poly q) :
    cellAddress p k f=cellAddress p k g ↔ modulus p k ∣ f-g := by
  constructor
  · intro same
    apply Fintype.prod_dvd_of_coprime (fun i j h => (hp h).pow)
    intro i
    exact ((p i).blockPrefix_eq_iff _ _ _).mp (congrArg Fin.val (congrFun same i))
  · intro div
    funext i
    apply Fin.ext
    apply ((p i).blockPrefix_eq_iff _ _ _).mpr
    exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans div

/-- Finite polynomial Chinese remainder theorem, with the residues in the
real radical-inverse ordering of the canonical cell addresses. -/
def canonicalEquiv (hp : CoprimeRadices p) :
    degreeLT (ZMod q) (canonicalLevel t k) ≃ BlockAddresses q t k := by
  letI := Fintype.ofEquiv (Fin (canonicalLevel t k) → ZMod q) (degreeLTEquiv _ _).symm.toEquiv
  apply Equiv.ofBijective (fun f : degreeLT (ZMod q) (canonicalLevel t k) => cellAddress p k f)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro f g same
    apply Subtype.ext
    by_contra ne
    have dv := (cellAddress_eq_iff p k hp f g).mp same
    have le := degree_le_of_dvd dv (sub_ne_zero.mpr ne)
    have lt := degree_sub_le (f : Poly q) g |>.trans_lt
      (max_lt (mem_degreeLT.mp f.property) (mem_degreeLT.mp g.property))
    rw [degree_eq_natDegree (modulus_ne_zero p k),modulus_natDegree] at le
    exact (not_lt_of_ge le) lt
  · rw [Fintype.card_congr (degreeLTEquiv (ZMod q) _).toEquiv,Fintype.card_fun,
      Fintype.card_fin,ZMod.card,Fintype.card_pi]
    simp only [Fintype.card_fin,←pow_mul,Finset.prod_pow_eq_pow_sum,canonicalLevel]

@[simp] theorem canonicalEquiv_apply (hp : CoprimeRadices p) (f) :
    canonicalEquiv p k hp f = cellAddress p k f := rfl

def canonicalResidue (hp : CoprimeRadices p) (a : BlockAddresses q t k) : Poly q :=
  (canonicalEquiv p k hp).symm a

theorem canonicalResidue_spec (hp : CoprimeRadices p) (a : BlockAddresses q t k) :
    cellAddress p k (canonicalResidue p k hp a)=a :=
  (canonicalEquiv p k hp).apply_symm_apply a

theorem canonical_preimage (hp : CoprimeRadices p) (a : BlockAddresses q t k) (f : Poly q) :
    cellAddress p k f=a ↔ ∃ g, f=canonicalResidue p k hp a + g*modulus p k := by
  conv_lhs => rw [←canonicalResidue_spec p k hp a,cellAddress_eq_iff p k hp]
  constructor
  · rintro ⟨g,h⟩
    exact ⟨g,by linear_combination h⟩
  · rintro ⟨g,h⟩
    exact ⟨g,by linear_combination h⟩

end
end AlmostNets
