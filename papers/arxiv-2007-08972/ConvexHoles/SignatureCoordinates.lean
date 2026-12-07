import ConvexHoles.PlanarCrossing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace ConvexHoles
open Finset Function Set
open scoped Classical
noncomputable section

theorem chart_of_functional (X : Space 2 →ₗ[ℝ] ℝ) (nz : X≠0) :
    ∃ E : Space 2 ≃ₗ[ℝ] Space 2,∀p,E p 0=X p := by
  let q (i : Fin 2) : Space 2 := EuclideanSpace.single i 1
  have reconstruct (p : Space 2) : p=p 0 • q 0+p 1 • q 1 := by
    ext i
    fin_cases i <;> simp [q,EuclideanSpace.single_apply]
  have Xrep (p : Space 2) : X p=p 0*X (q 0)+p 1*X (q 1) := by
    conv_lhs => rw [reconstruct p,map_add,map_smul,map_smul]
    rfl
  let k : Fin 2 := if X (q 0)=0 then 0 else 1
  let T : Space 2 →ₗ[ℝ] Space 2 := {
    toFun p := WithLp.toLp 2 ![X p,p k]
    map_add' a b := by ext i; fin_cases i <;> simp
    map_smul' c a := by ext i; fin_cases i <;> simp }
  have inj : Injective T := by
    intro a b eq
    have e₀ : X a=X b := congrArg (fun p : Space 2 => p 0) eq
    have e₁ : a k=b k := congrArg (fun p : Space 2 => p 1) eq
    rw [Xrep a,Xrep b] at e₀
    by_cases z : X (q 0)=0
    · have ne : X (q 1)≠0 := by
        intro v
        apply nz
        ext p
        simpa [z,v] using Xrep p
      have e : a 0=b 0 := by simpa [k,z] using e₁
      have f : a 1=b 1 := mul_right_cancel₀ ne (by simpa [z] using e₀)
      ext i
      fin_cases i
      · exact e
      · exact f
    · have f : a 1=b 1 := by simpa [k,z] using e₁
      have e : a 0=b 0 := mul_right_cancel₀ z (add_right_cancel (f ▸ e₀))
      ext i
      fin_cases i
      · exact e
      · exact f
  exact ⟨LinearEquiv.ofInjectiveEndo T inj,fun _ => rfl⟩

/-- Choose an invertible linear change of coordinates in which all points
have distinct first coordinates and the two colors occupy contiguous blocks.
The choice also preserves the strict comparisons of the separating height. -/
theorem signature_coordinates (A B : Finset (Space 2)) (ha : A.Nonempty) (hb : B.Nonempty)
    (L : Space 2 →ₗ[ℝ] ℝ) (sep : ∀a∈A,∀b∈B,L a<L b) :
    ∃ E : Space 2 ≃ₗ[ℝ] Space 2,Set.InjOn (fun x => (E x) 0) ((A∪B : Finset _):Set _) ∧
      (∀x∈A∪B,∀y∈A∪B,L x<L y → E x 0<E y 0) ∧ ∀a∈A,∀b∈B,E a 0<E b 0 := by
  let V := A∪B
  obtain ⟨f,inj⟩ := separating_functional V
  let M := insert 0 ((V.product V).image (fun xy => (f xy.1-f xy.2)/(L xy.2-L xy.1)))
  let c := M.max' (Finset.insert_nonempty ..)+1
  let X := c • L+f
  have keep (x) (hx : x∈V) (y) (hy : y∈V) (lt : L x<L y) : X x<X y := by
    have mem : (f x-f y)/(L y-L x)∈M := mem_insert_of_mem (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)
    have bd : (f x-f y)/(L y-L x)<c := lt_of_le_of_lt (M.le_max' _ mem) (lt_add_one _)
    have bound := (div_lt_iff₀ (sub_pos.mpr lt)).mp bd
    change c*L x+f x<c*L y+f y
    rw [mul_sub] at bound
    linarith
  have sepX (a) (av : a∈A) (b) (bv : b∈B) := keep a (Finset.mem_union_left B av) b (Finset.mem_union_right A bv) (sep a av b bv)
  obtain ⟨a,av⟩ := ha
  obtain ⟨b,bv⟩ := hb
  have nz : X≠0 := fun zero => by simpa [zero] using sepX a av b bv
  obtain ⟨E,hE⟩ := chart_of_functional X nz
  refine ⟨E,?_,fun x hx y hy lt => by simpa [hE] using keep x hx y hy lt,fun x hx y hy => by simpa [hE] using sepX x hx y hy⟩
  intro x hx y hy eq
  simp only [hE] at eq
  rcases lt_trichotomy (L x) (L y) with less|same|more
  · exact False.elim ((keep x hx y hy less).ne eq)
  · apply inj hx hy
    change c*L x+f x=c*L y+f y at eq
    rw [same] at eq
    exact add_left_cancel eq
  · exact False.elim ((keep y hy x hx more).ne eq.symm)

end
end ConvexHoles
