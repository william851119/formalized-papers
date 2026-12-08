import EntropyTuran.Extremal.Blowup

namespace EntropyTuran.Extremal
open Finset CliquePowers Spectral
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {B : Finset (Finset V)} {k : ℕ}

theorem weight_le_radius (hu : Uniform B k) (w : V → ℝ) (hw : w ∈ stdSimplex ℝ V) :
    (k.factorial : ℝ)*(∑e∈B,∏v∈e,w v) ≤ radius B k 1 := by
  rw [radius_one B hu]
  refine le_csSup ?_ ?_
  swap
  · exact Or.inr ⟨w,hw,rfl⟩
  refine ⟨1,?_⟩
  rintro z (rfl|⟨x,hx,rfl⟩)
  · exact zero_le_one
  · let none : Family := fun _ _ => False
    have free : HomFree none B := fun _ _ h => h.elim
    rw [←unordered_polynomial B hu]
    exact (polynomial_le_extremal hu free x hx (n:=k) le_rfl).trans (extremalDensity_le_one none k k)

/-- The single-edge lower bound following Theorem 1.5. The weight of every
vertex of the selected edge is 1/k and all remaining vertices have weight zero. -/
theorem edge_radius_lower (hu : Uniform B k) (ne : B.Nonempty) (hk : 0<k) :
    (k.factorial : ℝ)/(k:ℝ)^k ≤ radius B k 1 := by
  obtain ⟨E,hE⟩ := ne
  have card := hu E hE
  let w (v : V) : ℝ := if v∈E then (k:ℝ)⁻¹ else 0
  have nn (v : V) : 0≤w v := by dsimp [w]; split <;> positivity
  have pos : (k:ℝ)≠0 := Nat.cast_ne_zero.mpr hk.ne'
  have hw : w∈stdSimplex ℝ V := by
    refine ⟨nn,?_⟩
    simp [w,sum_ite_mem,card,nsmul_eq_mul,pos]
  have term : (∏v∈E,w v)=(k:ℝ)⁻¹^k := by
    rw [prod_congr rfl (fun i hi => if_pos hi)]
    simp [card]
  have bound := single_le_sum (f:=fun e : Finset V=>∏v∈e,w v) (fun e _=>prod_nonneg (fun v _=>nn v)) hE
  have le := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg k.factorial : (0:ℝ)≤_)
  simpa only [term,inv_pow,div_eq_mul_inv] using le.trans (weight_le_radius hu w hw)

theorem uniform_radius_lower [Nonempty V] (hu : Uniform B k) :
    (k.factorial:ℝ)*B.card / (Fintype.card V:ℝ)^k ≤ radius B k 1 := by
  have ne : (Fintype.card V:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let w (_ : V) : ℝ := (Fintype.card V : ℝ)⁻¹
  have hw : w∈stdSimplex ℝ V := ⟨fun _=>by dsimp [w]; positivity,by simp [w,nsmul_eq_mul,ne]⟩
  have term (e : Finset V) (he : e∈B) : (∏v∈e,w v)=(Fintype.card V:ℝ)⁻¹^k := by simp [w,hu e he]
  have b := weight_le_radius hu w hw
  rw [sum_congr rfl term] at b
  simpa only [sum_const,nsmul_eq_mul,inv_pow,div_eq_mul_inv,mul_assoc] using b

end
end EntropyTuran.Extremal
