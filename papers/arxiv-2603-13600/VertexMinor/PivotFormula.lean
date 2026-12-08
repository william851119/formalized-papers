import VertexMinor.PivotTransform
import Mathlib.Data.List.OfFn

namespace VertexMinor.Kernel
open Matrix SimpleGraph
open scoped Classical
noncomputable section
variable {V U : Type*} {r : ℕ}

def pivotList (w : Fin r ↪ V) : List V := List.ofFn w

def rest (w : Fin (r+1) ↪ V) : Fin r ↪ V :=
  ⟨fun i => w i.succ,w.injective.comp (Fin.succ_injective _)⟩

def cross (G : SimpleGraph V) (x : V) (w : Fin r ↪ V) : Fin r → F :=
  fun j => of_adj G x (w j)

private theorem restrict_tail (G : SimpleGraph V) (w : Fin (r+1) ↪ V) :
    (localCompl G (w 0)).comap (rest w)=tailGraph (G.comap w) := by
  unfold tailGraph
  rw [←comap_localCompl G w 0]
  rfl

private theorem cross_step (G : SimpleGraph V) (w : Fin (r+1) ↪ V) (x : V)
    (outside : ∀ i,x≠w i) :
    cross (localCompl G (w 0)) x (rest w) =
      fun j => cross G x w j.succ + cross G x w 0 * of_adj (G.comap w) j.succ 0 := by
  funext j
  change of_adj (localCompl G (w 0)) x (w j.succ) = _
  rw [bit_compl _ _ _ _ (outside j.succ)]
  rfl

/-- Each pivot adds the product of the two current cross-edge bits. The
triangular transformation records these current bits for the whole order. -/
theorem pivot_dot (G : SimpleGraph V) (w : Fin r ↪ V) (x y : V) (xy : x≠y)
    (hx : ∀ j,x≠w j) (hy : ∀ j,y≠w j) :
    of_adj (atVertices G (pivotList w)) x y =
      of_adj G x y + transform (G.comap w) (cross G x w) ⬝ᵥ transform (G.comap w) (cross G y w) := by
  induction r generalizing G with
  | zero => simp [pivotList,dotProduct]
  | succ r ih =>
    have seq : pivotList w=w 0::pivotList (rest w) := List.ofFn_succ ..
    rw [seq,atVertices_cons,ih (localCompl G (w 0)) (rest w) (fun j => hx j.succ) (fun j => hy j.succ),
      bit_compl _ _ _ _ xy,restrict_tail,cross_step G w x hx,cross_step G w y hy]
    simp only [dotProduct]
    rw [Fin.sum_univ_succ (n:=r)]
    simp only [transform_zero,transform_succ]
    change (_+_)+_= _+(_+_)
    exact add_assoc ..

def crossMatrix (G : SimpleGraph V) (u : U ↪ V) (w : Fin r ↪ V) : Matrix U (Fin r) F :=
  fun a b => of_adj G (u a) (w b)

/-- Claim 3.2 for arbitrary labelled targets and any ordered list of distinct
auxiliary vertices. The same invertible symmetric matrix works for every pair
of target vertices and depends only on the induced auxiliary graph. -/
theorem claim3_2 (G : SimpleGraph V) (u : U ↪ V) (w : Fin r ↪ V) (outside : ∀ i j,u i≠w j) :
    ∃ M : Matrix (Fin r) (Fin r) F, M=pivotMatrix (G.comap w) ∧ M.IsSymm ∧ IsUnit M ∧
      ∀ i j, i≠j → of_adj (atVertices G (pivotList w)) (u i) (u j) =
        of_adj G (u i) (u j) + (crossMatrix G u w * M * (crossMatrix G u w)ᵀ) i j := by
  let B := G.comap w
  refine ⟨_,rfl,pivotMatrix_symm B,pivotMatrix_unit B,?_⟩
  intro i j ij
  rw [pivot_dot _ _ _ _ (u.injective.ne ij) (outside i) (outside j),gram]
  congr 1
  rw [Matrix.dotProduct_mulVec]
  rfl

end
end VertexMinor.Kernel
