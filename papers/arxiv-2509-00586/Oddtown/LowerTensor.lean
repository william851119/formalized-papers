import Oddtown.Correction
import Oddtown.ComponentRank
import Oddtown.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Oddtown
open Finset Matrix
open scoped Classical
noncomputable section

variable {β R : Type*} [Fintype β] [CommRing R] {ι κ μ : β → Type*}

/-- The iterated Kronecker product, indexed by tuples of rows and columns. -/
def tensor (A : ∀ b, Matrix (ι b) (κ b) R) :
    Matrix ((b : β) → ι b) ((b : β) → κ b) R :=
  fun x y => ∏ b, A b (x b) (y b)

theorem tensor_mul [∀ b, Fintype (κ b)]
    (A : ∀ b, Matrix (ι b) (κ b) R) (B : ∀ b, Matrix (κ b) (μ b) R) :
    tensor (fun b => A b * B b) = tensor A * tensor B := by
  ext i j
  simp only [tensor,Matrix.mul_apply,←prod_mul_distrib]
  exact Fintype.prod_sum _

theorem tensor_transpose (A : ∀ b, Matrix (ι b) (κ b) R) :
    (tensor A).transpose = tensor (fun b => (A b).transpose) := rfl

theorem innerRank_tensor [∀ b, Fintype (κ b)] (A : ∀ b, Matrix (ι b) (κ b) R) :
    innerRank (tensor A) ≤ ∏ b, innerRank (A b) := by
  choose X Y eq using fun b => factorsThrough_innerRank (A b)
  have fac := factorsThrough_mul (tensor X) (tensor Y)
  rw [←tensor_mul,show (fun b => X b * Y b)=A from funext (fun b => (eq b).symm)] at fac
  simpa only [Fintype.card_pi,Fintype.card_fin] using factorsThrough_iff.mp fac

theorem tensor_binary (A : ∀ b, Matrix (ι b) (κ b) R) (bin : ∀ b, Binary (A b)) :
    Binary (tensor A) := by
  intro i j
  by_cases z : ∃ b, A b (i b) (j b)=0
  · obtain ⟨b,hb⟩ := z
    exact Or.inl (prod_eq_zero (mem_univ b) hb)
  · exact Or.inr (prod_eq_one (fun b _ => (bin b _ _).resolve_left (fun h => z ⟨b,h⟩)))

theorem tensor_map {S : Type*} [CommRing S] (A : ∀ b, Matrix (ι b) (κ b) R) (f : R →+* S) :
    (tensor A).map f = tensor (fun b => (A b).map f) := by
  ext i j
  exact map_prod f _ _

/-- Oddtown conditions on the rows of a rectangular binary matrix. -/
structure OddRows {ι κ : Type*} [Fintype κ] {ℓ : ℕ} (A : Matrix ι κ (ZMod ℓ)) : Prop where
  binary : Binary A
  self : ∀ i, (A * A.transpose) i i ≠ 0
  mixed : ∀ i j, i ≠ j → (A * A.transpose) i j = 0

variable {L I J : Type*} [Fintype J]

/-- The support of a matrix row. The nonzero diagonal Gram entries guarantee
that distinct rows define distinct sets. -/
def rowSupport {ℓ : ℕ} (A : Matrix I J (ZMod ℓ)) (i : I) : Finset J :=
  univ.filter fun j => A i j = 1

theorem gram_eq_inter_card {ℓ : ℕ} [Nontrivial (ZMod ℓ)]
    {A : Matrix I J (ZMod ℓ)} (bin : Binary A) (i k : I) :
    (A * A.transpose) i k = ((rowSupport A i ∩ rowSupport A k).card : ZMod ℓ) := by
  classical
  have inter : rowSupport A i ∩ rowSupport A k =
      univ.filter (fun j => A i j=1 ∧ A k j=1) := by ext j; simp [rowSupport]
  rw [Matrix.mul_apply,inter,←Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro j _
  rcases bin i j with h|h <;> rcases bin k j with t|t <;> simp [h,t]

theorem OddRows.realize [Fintype I] {ℓ : ℕ} [Nontrivial (ZMod ℓ)]
    {A : Matrix I J (ZMod ℓ)} (h : OddRows A) :
    ∃ F : Finset (Finset J), IsOddtown ℓ F ∧ F.card = Fintype.card I := by
  classical
  have inj : Function.Injective (rowSupport A) := by
    intro i k eq
    by_contra ne
    exact h.self i (by simpa only [gram_eq_inter_card h.binary,←eq] using h.mixed i k ne)
  refine ⟨univ.image (rowSupport A),⟨?_,?_⟩,by simp [card_image_of_injective _ inj]⟩
  · intro S hS
    obtain ⟨i,_,rfl⟩ := mem_image.mp hS
    intro dvd
    apply h.self i
    rw [gram_eq_inter_card h.binary, inter_self]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  · intro S hS T hT ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hS
    obtain ⟨j,_,rfl⟩ := mem_image.mp hT
    simpa only [gram_eq_inter_card h.binary,ZMod.natCast_eq_zero_iff] using
      h.mixed i j (fun eq => ne (congrArg _ eq))

end
end Oddtown
