import VertexMinor.Coefficient
import VertexMinor.OrderedPivot
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace VertexMinor.Bipartite
open Finset Matrix EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical Matrix Kronecker
noncomputable section
variable {I J T : Type*} [Fintype I] [Fintype J] [Fintype T] [DecidableEq I] [DecidableEq J] [DecidableEq T]

def edgeEmbedding (I J : Type*) : (I×J) ↪ Pair (I⊕J) where
  toFun p := ⟨s(Sum.inl p.1,Sum.inr p.2),by simp [Sym2.mk_isDiag_iff]⟩
  inj' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have eq : s(Sum.inl a,Sum.inr b)=s(Sum.inl c,Sum.inr d) := congrArg Subtype.val h
    simpa [Sym2.eq_iff] using eq

def rectBit (M : Matrix T T Bit) (X : (I⊕J)×T→Bit) (p : I×J) :=
  (fun i=>X (.inl p.1,i)) ⬝ᵥ (M *ᵥ fun j=>X (.inr p.2,j))

private def changeRight (M : Matrix T T Bit) : (((I⊕J)×T)→Bit) →ₗ[Bit] (((I⊕J)×T)→Bit) where
  toFun x y := match y.1 with
    | .inl i => x (.inl i,y.2)
    | .inr j => (M *ᵥ (fun t=>x (.inr j,t))) y.2
  map_add' x y := by funext ⟨u,t⟩; cases u <;> first | rfl | exact congrFun (mulVec_add ..) t
  map_smul' c x := by funext ⟨u,t⟩; cases u <;> first | rfl | exact congrFun (mulVec_smul ..) t

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
private theorem changeRight_inj (M : Matrix T T Bit) (unit : IsUnit M) :
    Function.Injective (changeRight (I:=I) (J:=J) M) := by
  intro x y h
  funext ⟨u,t⟩
  cases u with
  | inl i => exact congrFun h (.inl i,t)
  | inr j =>
    apply congrFun ((Matrix.mulVec_injective_iff_isUnit ..).mpr unit (a₁:=fun t=>x (.inr j,t))
      (a₂:=fun t=>y (.inr j,t)) (funext fun t=>congrFun h (.inr j,t)))

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
private theorem edge_gram (M : Matrix T T Bit) (X : (I⊕J)×T→Bit) (u : I×J) :
    gramBit (1 : Matrix T T Bit) (changeRight M X) (edgeEmbedding I J u)=rectBit M X u := by
  let e := edgeEmbedding I J u
  have eq : s(e.val.out.1,e.val.out.2) = s(Sum.inl u.1,Sum.inr u.2) := e.val.out_eq
  change (fun j=>changeRight M X (e.val.out.1,j)) ⬝ᵥ ((1 : Matrix T T Bit) *ᵥ
    fun j=>changeRight M X (e.val.out.2,j))=_
  rw [one_mulVec]
  rcases Sym2.eq_iff.mp eq with h|h <;> rw [h.1,h.2]
  · rfl
  · exact dotProduct_comm _ _

private theorem transform_polar {D : Type*} [Fintype D] [DecidableEq D]
    {f : (D→Bit)→Bit} {A : Matrix D D Bit} (pol : HasPolar f A) (L : (D→Bit) →ₗ[Bit] (D→Bit)) :
    HasPolar (fun x=>f (L x)) (L.toMatrix'ᵀ * A * L.toMatrix') := by
  intro x y
  simp only [map_add,map_zero,←mulVec_mulVec,LinearMap.toMatrix'_mulVec]
  rw [dotProduct_transpose_mulVec,LinearMap.toMatrix'_mulVec,dotProduct_comm]
  exact pol _ _

theorem rect_rank {M : Matrix T T Bit} (unit : IsUnit M) (S : Finset (I×J)) :
    ∃ A, HasPolar (fun X=>∑p∈S,rectBit M X p) A ∧
      A.rank=graphRank (maskGraph (S.map (edgeEmbedding I J)))*Fintype.card T := by
  let E := S.map (edgeEmbedding I J)
  let L := changeRight (I:=I) (J:=J) M
  let A := (maskGraph E).adjMatrix Bit ⊗ₖ (1:Matrix T T Bit)
  have h := transform_polar (gram_polar (1:Matrix T T Bit) Matrix.isSymm_one E) L
  refine ⟨L.toMatrix'ᵀ*A*L.toMatrix',?_,?_⟩
  · have repr (x) : (∑e∈E,gramBit (1:Matrix T T Bit) (L x) e)=∑p∈S,rectBit M x p := by
      simp [E,L,sum_map,edge_gram]
    simpa only [repr] using h
  · have lu : IsUnit L.toMatrix' := (Matrix.mulVec_injective_iff_isUnit ..).mp (by
      intro x y h
      exact changeRight_inj M unit (by simpa [LinearMap.toMatrix'_mulVec,L] using h))
    rw [rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp lu),
      rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.isUnit_transpose ..).mpr lu)),
      rank_kronecker,rank_one]
    rfl
end
end VertexMinor.Bipartite
