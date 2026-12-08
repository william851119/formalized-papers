import VertexMinor.AdaptivePivots
import VertexMinor.BipartiteFairCharacter
import Mathlib.Data.List.NodupEquivFin

namespace VertexMinor.Bipartite
open Matrix Finset EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {r : ℕ} {I J : Type*}

def support (B : Sq r) (S : Finset (Fin r)) (x : Diag r) := (order B S x).toFinset

theorem order_nodup (B : Sq r) (S : Finset (Fin r)) (x : Diag r) : (order B S x).Nodup := by
  simpa [diagonalPairs,List.map_map,Function.comp_def] using (order_legal B S x).disjoint.1

def positions (B : Sq r) (S : Finset (Fin r)) (x : Diag r) :
    Fin (order B S x).length ≃ ↥(support B S x) :=
  ((order_nodup B S x).getEquiv _).trans (Equiv.subtypeEquivRight (fun _=>List.mem_toFinset.symm))

def block (B : Sq r) (S : Finset (Fin r)) (x : Diag r) : Matrix (support B S x) (support B S x) Bit :=
  let L := order B S x
  let e := positions B S x
  (kernel ((B+diagonal x).submatrix L.get L.get)).submatrix e.symm e.symm

theorem block_unit (B : Sq r) (S : Finset (Fin r)) (x : Diag r) : IsUnit (block B S x) :=
  (Matrix.isUnit_submatrix_equiv ..).mpr (kernel_unit _)

def fullMatrix (A : I×J→Bit) (X : I×Fin r→Bit) (Y : J×Fin r→Bit) (B : Sq r) :
    Matrix (I⊕Fin r) (J⊕Fin r) Bit :=
  fromBlocks (Matrix.of (Function.curry A)) (Matrix.of (Function.curry X))
    (Matrix.of (fun i j=>Y (j,i))) B

def fullPairs (L : List (Fin r)) : List ((I⊕Fin r)×(J⊕Fin r)) :=
  L.map fun i=>(Sum.inr i,Sum.inr i)

theorem legal_from_submatrix {U V : Type*} (A : Matrix I J Bit) (u : U→I) (v : V→J) (L : List (U×V))
    (h : Legal (A.submatrix u v) L) : Legal A (L.map (Prod.map u v)) := by
  induction L generalizing A with
  | nil => exact .nil _
  | cons hd L ih =>
    obtain ⟨i,j⟩ := hd
    cases h with
    | cons hit next => exact Legal.cons hit (ih (schur A (u i) (v j)) next)

theorem full_legal (A : I×J→Bit) (B : Sq r) (S : Finset (Fin r)) (x : Diag r)
    (X : I×Fin r→Bit) (Y : J×Fin r→Bit) :
    Legal (fullMatrix A X Y (B+diagonal x)) (fullPairs (order B S x)) := by
  have h := legal_from_submatrix (fullMatrix A X Y (B+diagonal x)) Sum.inr Sum.inr _ (order_legal B S x)
  simpa [diagonalPairs,fullPairs,List.map_map,Function.comp_def] using h

def maskToggle (B : Sq r) (x : Diag r) (X : I×Fin r→Bit) (Y : J×Fin r→Bit) (S : Finset (Fin r)) :=
  rectangularToggle (Fair.pad (support B S x) (block B S x)) X Y

/-- The padded invertible block describes every retained entry after the selected legal pivots. -/
theorem after_full (A : I×J→Bit) (B : Sq r) (S : Finset (Fin r)) (x : Diag r)
    (X : I×Fin r→Bit) (Y : J×Fin r→Bit) (i : I) (j : J) :
    after (fullMatrix A X Y (B+diagonal x)) (fullPairs (order B S x)) (.inl i) (.inl j) =
      A (i,j)+maskToggle B x X Y S (i,j) := by
  let L := order B S x
  let e := positions B S x
  let K := kernel ((B+diagonal x).submatrix L.get L.get)
  let M := fullMatrix A X Y (B+diagonal x)
  have listEq : fullPairs (I:=I) (J:=J) L=List.ofFn (fun u : Fin L.length=>(Sum.inr (L.get u),Sum.inr (L.get u))) :=
    (List.ofFn_getElem_eq_map L (fun z=>(Sum.inr z,Sum.inr z))).symm
  rw [show order B S x=L from rfl,listEq,after_dot]
  change A (i,j)+(fun t=>X (i,L.get t)) ⬝ᵥ (K *ᵥ fun t=>Y (j,L.get t))=A (i,j)+_
  apply congrArg (A (i,j)+·)
  rw [maskToggle,rectangularToggle,Fair.pad_dot,block,submatrix_mulVec_equiv]
  have read (t : Fin L.length) : (e t).val=L.get t := rfl
  have inverse (a : support B S x) : L.get (e.symm a)=a.val := (read (e.symm a)).symm.trans
    (congrArg Subtype.val (e.apply_symm_apply a))
  simp only [dotProduct,Function.comp_apply]
  change (∑ t,X (i,L.get t)*(K *ᵥ fun u=>Y (j,L.get u)) t) =
    ∑ a : support B S x,X (i,a.val)*(K *ᵥ fun u=>Y (j,(e u).val)) (e.symm a)
  simpa only [read,inverse] using (Equiv.sum_comp e.symm (fun t=>X (i,L.get t)*(K *ᵥ fun u=>Y (j,L.get u)) t)).symm

end
end VertexMinor.Bipartite
