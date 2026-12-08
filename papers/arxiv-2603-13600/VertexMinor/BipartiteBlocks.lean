import EvenDegeneracy.Random.IndependentBlocks
import EvenDegeneracy.Stars.PairedCoordinates
import VertexMinor.BipartiteRestriction

namespace VertexMinor.Bipartite
open Finset CliquePowers.Entropy EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

private def blocksIndex (U V : Type*) (n : ℕ) :
    ((Fin n×Fin n)⊕((U×V)⊕((U⊕V)×Fin n))) ≃ ((U⊕Fin n)×(V⊕Fin n)) where
  toFun
    | .inl (a,b) => (.inr a,.inr b)
    | .inr (.inl (x,y)) => (.inl x,.inl y)
    | .inr (.inr (.inl x,b)) => (.inl x,.inr b)
    | .inr (.inr (.inr y,a)) => (.inr a,.inl y)
  invFun
    | (.inr a,.inr b) => .inl (a,b)
    | (.inl x,.inl y) => .inr (.inl (x,y))
    | (.inl x,.inr b) => .inr (.inr (.inl x,b))
    | (.inr a,.inl y) => .inr (.inr (.inr y,a))
  left_inv := by rintro (⟨_,_⟩|⟨_,_⟩|⟨(_|_),_⟩) <;> rfl
  right_inv := by rintro ⟨(_|_),(_|_)⟩ <;> rfl

def packRect {n : ℕ} (B : Fin n×Fin n→Bit) (D : U×V→Bit) (X : (U⊕V)×Fin n→Bit) :
    (U⊕Fin n)×(V⊕Fin n)→Bit
  | (.inr a,.inr b) => B (a,b)
  | (.inl x,.inl y) => D (x,y)
  | (.inl x,.inr b) => X (.inl x,b)
  | (.inr a,.inl y) => X (.inr y,a)

private theorem split_expect {A C : Type*} [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C]
    {p : ℝ} (hp : 0≤p) (hq : p≤1) (f : (A⊕C→Bit)→ℝ) :
    ∑ z,(iidBits p hp hq (A⊕C)).mass z*f z =
      ∑ a,(iidBits p hp hq A).mass a*∑ c,(iidBits p hp hq C).mass c*f (Sum.elim a c) := by
  let e := Equiv.sumArrowEquivProdArrow A C Bit
  rw [←e.symm.sum_comp (fun z=>(iidBits p hp hq (A⊕C)).mass z*f z),Fintype.sum_prod_type]
  simp only [mul_sum,iidBits,Fintype.prod_sum_type,mul_assoc]
  rfl

/-- The auxiliary, retained and two cross rectangles expose disjoint independent edge bits. -/
theorem biased_rect_expect {n : ℕ} {p : ℝ} (hp : 0≤p) (hq : p≤1)
    (f : (((U⊕Fin n)×(V⊕Fin n))→Bit)→ℝ) :
    ∑ H,(iidBits p hp hq ((U⊕Fin n)×(V⊕Fin n))).mass H*f H =
      ∑ B,(iidBits p hp hq (Fin n×Fin n)).mass B*
      ∑ D,(iidBits p hp hq (U×V)).mass D*
      ∑ X,(iidBits p hp hq ((U⊕V)×Fin n)).mass X*f (packRect B D X) := by
  let e := blocksIndex U V n
  rw [←iid_relabel e hp hq,push_expect,split_expect]
  apply sum_congr rfl
  intro B _
  congr 1
  rw [split_expect]
  apply sum_congr rfl
  intro D _
  congr 1
  apply sum_congr rfl
  intro X _
  congr 2
  funext z
  rcases z with ⟨(_|_),(_|_)⟩ <;> rfl

end
end VertexMinor.Bipartite
