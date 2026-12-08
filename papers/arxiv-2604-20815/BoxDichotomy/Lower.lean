import BoxDichotomy.CoherentCount

namespace BoxDichotomy
open Filter Finset Real
open scoped Classical Topology
noncomputable section

/-- The explicit point–rectangle base of Theorem 2.2. False indexes the points
and true indexes full closed rectangles. Both coordinate directions are real. -/
def planarDirections (i : Bool) : Finset Bool := if i then univ else ∅

theorem theorem2_2 (t : ℕ) (ht : 2≤t) : ∀ᶠ n : ℕ in atTop,
    ∃ B : Family Bool (fun _ : Bool=>Fin n), HasDirections B planarDirections ∧ Free B t ∧
      (1/32:ℝ)*t*n*log n/log (log n) ≤ edgeCount B := by
  filter_upwards [DigitLines.theorem2_2_grid t ht] with n avail
  obtain ⟨G,free,count⟩ := avail
  refine ⟨G.family false true false true planarDirections, G.family_directions false true false true planarDirections ?_,
    G.family_free (by omega) free (by decide) (by decide) planarDirections,?_⟩
  · rintro (_|_) h <;> simp [planarDirections] at *
  · rw [G.family_count (by decide : false≠true) (by decide : false≠true)]
    simpa using count

/-- The threshold for the 2-coherent construction can be chosen before the
dimension, the number of parts and their direction sets. -/
theorem coherent_construction_threshold (t : ℕ) (ht : 2≤t) :
    ∃ n₀ : ℕ, ∀ n≥n₀, ∀ {D P : Type*} [Fintype D] [Fintype P] (F : P→Finset D),
      TwoCoherent F → 2≤Fintype.card P → ∃ B : Family D (fun _ : P=>Fin n),
        HasDirections B F ∧ Free B t ∧
        (1/32:ℝ)*t*(n:ℝ)^(Fintype.card P-1)*log n/log (log n) ≤ edgeCount B := by
  obtain ⟨n₀,enough⟩ := eventually_atTop.1 (DigitLines.theorem2_2_grid t ht)
  refine ⟨n₀,?_⟩
  intro n hn D P _ _ F coherent parts
  obtain ⟨k,a,b,ab,dirs⟩ := coherent
  obtain ⟨l,lk⟩ := Fintype.exists_ne_of_one_lt_card parts k
  obtain ⟨G,free,count⟩ := enough n hn
  refine ⟨G.family k l a b F,G.family_directions k l a b F dirs,
    G.family_free (by omega) free lk.symm ab F,?_⟩
  rw [G.family_count lk.symm ab F,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
  have exp : Fintype.card P-1=(Fintype.card P-2)+1 := by omega
  calc
    _ = ((1/32:ℝ)*t*n*log n/log (log n))*(n:ℝ)^(Fintype.card P-2) := by rw [exp,pow_succ]; ring
    _ ≤ (G.incidenceCount:ℝ)*(n:ℝ)^(Fintype.card P-2) := mul_le_mul_of_nonneg_right count (by positivity)

/-- Theorem 2.1. Coherent directions lift the planar incidence lower bound. -/
theorem theorem2_1 {D P : Type*} [Fintype D] [Fintype P] (F : P→Finset D)
    (coherent : TwoCoherent F) (parts : 2≤Fintype.card P) (t : ℕ) (ht : 2≤t) :
    ∀ᶠ n : ℕ in atTop, (1/32:ℝ)*t*(n:ℝ)^(Fintype.card P-1)*log n/log (log n) ≤
      z F (fun _=>n) t := by
  obtain ⟨n₀,enough⟩ := coherent_construction_threshold t ht
  apply eventually_atTop.2
  refine ⟨n₀,fun n hn=>?_⟩
  obtain ⟨B,dir,free,count⟩ := enough n hn F coherent parts
  exact count.trans (by exact_mod_cast le_z B dir free)

end
end BoxDichotomy
