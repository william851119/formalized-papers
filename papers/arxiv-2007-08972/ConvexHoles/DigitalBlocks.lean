import ConvexHoles.LocalJets
import ConvexHoles.PolynomialIndex
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.FieldTheory.Finiteness

namespace ConvexHoles
open Polynomial Finset
open scoped Classical
noncomputable section
variable {s : ℕ}

def blockCoefficients (a m : ℕ) : ↥(digitBlock a m) ≃ (Fin m → BitField) :=
  (blockPolynomial a m).trans ((Equiv.subtypeEquivRight fun _ => AlmostNets.mem_boundedPolys.trans mem_degreeLT.symm).trans
    (degreeLTEquiv BitField m).toEquiv)

def rowSeries (u : ℕ → Fin s → FormalBits) : Polynomial BitField →ₗ[BitField] (Fin s → FormalBits) :=
  Polynomial.lsum fun j => LinearMap.toSpanSingleton BitField _ (u j)

def indexSeries (u : ℕ → Fin s → FormalBits) (n : ℕ) := rowSeries u (indexPolynomial n)

theorem indexSeries_bits (u : ℕ → Fin s → FormalBits) (n : ℕ) :
    indexSeries u n=∑ j∈range (n+1),if n.testBit j then u j else 0 := by
  have hd : (indexPolynomial n).degree<n+1 :=
    mem_degreeLT.mp (((degreeLTEquiv (ZMod 2) (n+1)).symm
      (fun i => if n.testBit i.val then 1 else 0)).property)
  have fin := Polynomial.sum_fin (n:=n+1) (fun j (b : BitField) => b • u j) (fun _ => zero_smul ..) hd
  rw [←Fin.sum_univ_eq_sum_range (fun j => if n.testBit j then u j else 0)]
  change (indexPolynomial n).sum (fun j b => b • u j)=_
  rw [←fin]
  simp only [indexPolynomial_coeff,ite_smul,one_smul,zero_smul]

def jetRows (u : ℕ → Fin s → FormalBits) (k : Fin s → ℕ) (j : ℕ) : JetProduct k :=
  fun i => jet (k i) (u j i)

def digitalMap (u : ℕ → Fin s → FormalBits) (k : Fin s → ℕ) (m : ℕ) :
    (Fin m → BitField) →ₗ[BitField] JetProduct k :=
  Fintype.linearCombination BitField fun j : Fin m => jetRows u k j.val

theorem jets_on_block (u : ℕ → Fin s → FormalBits) (k : Fin s → ℕ) (a m : ℕ) (n : ↥(digitBlock a m)) :
    (fun i => jet (k i) (indexSeries u n.val i)) =
      (fun i => jet (k i) (indexSeries u (a*2^m) i)) + digitalMap u k m (blockCoefficients a m n) := by
  let f := (blockPolynomial a m n).val
  have small : f.degree<m := AlmostNets.mem_boundedPolys.mp (blockPolynomial a m n).property
  have eq := congrArg (rowSeries u) (blockPolynomial_shift a m n)
  rw [map_add] at eq
  change indexSeries u (a*2^m)+rowSeries u f=indexSeries u n.val at eq
  rw [←eq]
  have fin := Polynomial.sum_fin (fun j (b : BitField) => b • u j) (fun _ => zero_smul ..) small
  have low : rowSeries u f=∑ j : Fin m,(blockCoefficients a m n j) • u j.val := fin.symm
  rw [low]
  funext i
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,map_add,map_sum,map_smul,digitalMap,
    Fintype.linearCombination_apply,jetRows]

theorem digitalMap_onto (u : ℕ → Fin s → FormalBits) (k : Fin s → ℕ) (m : ℕ)
    (sp : Submodule.span BitField (jetRows u k '' Set.Iio m)=⊤) : Function.Surjective (digitalMap u k m) := by
  apply LinearMap.range_eq_top.mp
  rw [digitalMap,Fintype.range_linearCombination]
  convert sp using 2
  ext z
  exact ⟨fun ⟨j,h⟩ => ⟨j.val,j.isLt,h⟩,fun ⟨j,hj,h⟩ => ⟨⟨j,hj⟩,h⟩⟩

theorem digitalMap_fiber (u : ℕ → Fin s → FormalBits) (k : Fin s → ℕ) {m t : ℕ}
    (mt : t≤m) (sum : ∑ i,k i=m-t) (sp : Submodule.span BitField (jetRows u k '' Set.Iio m)=⊤)
    (v : JetProduct k) : Nat.card {x : Fin m → BitField // digitalMap u k m x=v}=2^t := by
  let L := digitalMap u k m
  have onto := digitalMap_onto u k m sp
  obtain ⟨x,hx⟩ := onto v
  have eqv : {y : Fin m → BitField // L y=v} ≃ LinearMap.ker L := {
    toFun y := ⟨y.val-x,by change L _=0; rw [map_sub,y.property,hx,sub_self]⟩
    invFun y := ⟨y.val+x,by rw [map_add,LinearMap.mem_ker.mp y.property,hx,zero_add]⟩
    left_inv _ := Subtype.ext (by simp)
    right_inv _ := Subtype.ext (by simp) }
  have rnk := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,jetProduct_finrank,Module.finrank_fin_fun,sum] at rnk
  rw [Nat.card_congr eqv,Module.natCard_eq_pow_finrank (K:=BitField),show Module.finrank BitField (LinearMap.ker L)=t by omega]
  simp [BitField]

end
end ConvexHoles
