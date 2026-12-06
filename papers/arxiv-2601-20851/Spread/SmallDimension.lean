import Spread.WeakNikodym
import Spread.PlaneVariance

/-! Two different marked witness lines meet in at most one point. -/

namespace Spread
open Finset
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] [Fintype F] {d : ℕ}

omit [Fintype F] in
private theorem affine_interpolation (l : Line F d) (s t k : F) :
    l.atParam (s+k*(t-s)) = (fun j => l.atParam s j + k*(l.atParam t j-l.atParam s j)) := by
  funext j
  simp only [Line.atParam]
  ring

private theorem linePoints_subset_of_pair (l l' : Line F d) (x y : Fin d → F) (ne : x≠y)
    (hx : x∈linePoints l ∩ linePoints l') (hy : y∈linePoints l ∩ linePoints l') :
    linePoints l ⊆ linePoints l' := by
  obtain ⟨s,hs⟩ := (mem_linePoints ..).mp (mem_inter.mp hx).1
  obtain ⟨t,ht⟩ := (mem_linePoints ..).mp (mem_inter.mp hy).1
  obtain ⟨u,hu⟩ := (mem_linePoints ..).mp (mem_inter.mp hx).2
  obtain ⟨v,hv⟩ := (mem_linePoints ..).mp (mem_inter.mp hy).2
  have dif : t-s ≠ 0 := sub_ne_zero.mpr (fun e => ne (hs.symm.trans (e ▸ ht)))
  intro z hz
  obtain ⟨a,rfl⟩ := (mem_linePoints ..).mp hz
  let k := (a-s)/(t-s)
  have key : s+k*(t-s)=a := by dsimp [k]; field_simp; ring
  apply (mem_linePoints ..).mpr
  refine ⟨u+k*(v-u),?_⟩
  rw [affine_interpolation,←key,affine_interpolation,hs,ht,hu,hv]

theorem distinct_line_intersection (l l' : Line F d) (different : linePoints l ≠ linePoints l') :
    (linePoints l ∩ linePoints l').card≤1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra ne
  apply different
  apply Finset.eq_of_subset_of_card_le (linePoints_subset_of_pair l l' x y ne hx hy)
  simp [linePoints_card]

theorem witness_other_center {N : Finset (Fin d → F)} {L : ↥Nᶜ → Line F d} (h : Associated N L)
    (i j : ↥Nᶜ) (ne : i≠j) : i.val ∉ linePoints (L j) := by
  intro e
  exact (mem_compl.mp i.property) ((h j).2 (mem_erase.mpr ⟨(fun eq => ne (Subtype.ext eq)),e⟩))

/-- In the plane, the private-point incidence bound applies to every weak Nikodym set. -/
theorem weak_plane_complement (N : Finset (Fin 2 → F)) (weak : IsWeakNikodym N) :
    (Nᶜ.card:ℝ) ≤ (Fintype.card F:ℝ)*(1+Real.sqrt ((Fintype.card F:ℝ)-1)) := by
  obtain ⟨L,hL⟩ := (weak_iff_associated N).mp weak
  have injective := associated_injective hL
  have h := planar_private_bound (Fintype.card F) Fintype.one_lt_card
    (X:=Fin 2 → F) (by simp) (Function.Embedding.subtype (·∈Nᶜ)) (fun i => linePoints (L i))
    (fun i => linePoints_card _) (fun i => (hL i).1) (witness_other_center hL)
    (fun i j ne => distinct_line_intersection _ _ (fun eq => ne (injective eq)))
  simpa only [Fintype.card_coe] using h

/-- The d=2 bound mentioned after Conjecture 1.1, without a spreadness hypothesis. -/
theorem weak_dimension_two (N : Finset (Fin 2 → F)) (weak : IsWeakNikodym N) :
    (Fintype.card F:ℝ)^2-2*(Fintype.card F:ℝ)^(3/2:ℝ) ≤ (N.card:ℝ) := by
  let q : ℝ := Fintype.card F
  have one : 1≤q := by dsimp [q]; exact_mod_cast (Fintype.one_lt_card (α:=F)).le
  have qp : 0<q := by linarith
  have sqrt1 : 1≤Real.sqrt q := by simpa using Real.sqrt_le_sqrt one
  have sqrt2 : Real.sqrt (q-1) ≤ Real.sqrt q := Real.sqrt_le_sqrt (by linarith)
  have defic := weak_plane_complement N weak
  change (Nᶜ.card:ℝ) ≤ q*(1+Real.sqrt (q-1)) at defic
  have cap : q*(1+Real.sqrt (q-1)) ≤ 2*q^(3/2:ℝ) := by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add qp, Real.rpow_one,← Real.sqrt_eq_rpow]
    nlinarith only [mul_nonneg qp.le (sub_nonneg.mpr sqrt1),mul_nonneg qp.le (sub_nonneg.mpr sqrt2)]
  have size : (Nᶜ.card:ℝ)+(N.card:ℝ)=q^2 := by
    have h := N.card_compl_add_card
    simp only [Fintype.card_fun,Fintype.card_fin] at h
    dsimp [q]
    exact_mod_cast h
  change q^2-2*q^(3/2:ℝ) ≤ _
  linarith

end
end Spread
