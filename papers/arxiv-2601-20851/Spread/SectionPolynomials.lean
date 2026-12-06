import Spread.Sections
import Spread.Clear

namespace Spread
open MvPolynomial
open scoped Classical
noncomputable section
variable {F E : Type*} [Field F] [Field E] {ι : Type*} [Fintype ι] {r : ℕ}

abbrev Coefficients (r : ℕ) := Option (Fin (r+1))

def Plane.coefficients (H : Plane F r) : Coefficients r → F := fun j ↦ j.elim H.offset H.normal

def form (v : Fin (r+1) → F) : MvPolynomial (Coefficients r) F :=
  ∑ j,X (some j)*C (v j)

def denom (L : ι → Line F (r+1)) : MvPolynomial (Coefficients r) F :=
  ∏ i,form (L i).direction

def numer (L : ι → Line F (r+1)) (a : Fin (r+1)) (x : ι × Fin r) :
    MvPolynomial (Coefficients r) F :=
  let l:=L x.1
  (C (l.origin (a.succAbove x.2))*form l.direction +
   (X none-form l.origin)*C (l.direction (a.succAbove x.2))) *
    ∏ j∈Finset.univ.erase x.1,form (L j).direction

theorem eval_form (φ : F →+* E) (x : Coefficients r → E) (v : Fin (r+1) → F) :
    eval₂Hom φ x (form v)=pairing (fun j ↦ x (some j)) (φ ∘ v) := by
  simp [form,pairing]

theorem eval_denom (φ : F →+* E) (H : Plane E r) (L : ι → Line F (r+1)) :
    eval₂Hom φ H.coefficients (denom L)=∏ i,pairing H.normal ((L i).extend φ).direction := by
  simp [denom,eval_form,Plane.coefficients,Line.extend]

theorem eval_numer_div (φ : F →+* E) (H : Plane E r) (L : ι → Line F (r+1))
    (trans : ∀ i,H.transverse ((L i).extend φ)) (x : ι × Fin r) :
    eval₂Hom φ H.coefficients (numer L H.axis x)/eval₂Hom φ H.coefficients (denom L) =
      H.sectionPoint ((L x.1).extend φ) x.2 := by
  let d (i : ι) := pairing H.normal ((L i).extend φ).direction
  have hd (i : ι) : d i≠0 := trans i
  have ht : (∏ i,d i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hd i)
  rw [eval_denom]
  apply (div_eq_iff ht).mpr
  change _ = _ * (∏ i,d i)
  rw [←Finset.mul_prod_erase Finset.univ d (Finset.mem_univ x.1)]
  simp only [numer,map_mul,map_add,map_sub,map_prod,eval₂Hom_C,eval₂Hom_X',eval_form]
  change (_*d x.1+(H.offset-pairing H.normal ((L x.1).extend φ).origin)*_)*_ =
    (_ + ((H.offset-pairing H.normal ((L x.1).extend φ).origin)/d x.1)*_) * (d x.1 * _)
  field_simp [hd]
  simp only [d,Plane.coefficients,Line.extend,Option.elim_some,Function.comp_apply]
  ring

theorem eval_cleared_section (φ : F →+* E) (H : Plane E r) (L : ι → Line F (r+1))
    (trans : ∀ i,H.transverse ((L i).extend φ)) (g : MvPolynomial (ι × Fin r) F) :
    eval₂Hom φ H.coefficients (cleared g (numer L H.axis) (denom L)) =
      eval₂Hom φ (fun x ↦ H.sectionPoint ((L x.1).extend φ) x.2) g *
        (eval₂Hom φ H.coefficients (denom L))^g.totalDegree := by
  have hd : eval₂Hom φ H.coefficients (denom L)≠0 := by
    rw [eval_denom]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ trans i)
  rw [eval_cleared _ _ _ _ _ hd]
  simp_rw [eval_numer_div φ H L trans]

end
end Spread
