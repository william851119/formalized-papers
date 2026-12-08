import ColorfulKK.CliqueColors
import ColorfulKK.CliqueMarginals
import ColorfulKK.ExtensionMixture

namespace ColorfulKK.Clique
open CliquePowers.Entropy EntropyTuran.Tents EntropyTuran.Mixture Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r d k : ℕ} (G : Graph V r)

/-- Claim 5.4 for an exchangeable ordered clique. Entropy is in nats. -/
theorem claim5_4 {P : Law (G.Sample d)} (symm : G.Symmetric P)
    (f : Fin k ↪ Fin d) {i j : Fin k} (ij : i ≠ j) :
    let Q := coordinates P f
    nats (vertexResample Q i) - nats Q = increment G P k ∧
      increment G P k - log (r + 2 - k : ℕ) ≤ nats (colorResample G Q i j) - nats Q := by
  have h := resampling_entropies G (coordinates_supported G P f) ij
  rwa [vertex_given G symm f i] at h

def otherIndices (j : Fin k) := (univ.erase j : Finset (Fin k))

def fixedComponent (P : Law (Tuple V k)) (j : Fin k) (a i : otherIndices j) :=
  if i = a then vertexResample P i.val else colorResample G P i.val j

omit [DecidableEq V] in
theorem fixed_disjoint {P : Law (Tuple V k)} (valid : Supported G P) (j : Fin k)
    (a : otherIndices j) : overlapAtMost 1 (fixedComponent G P j a) := by
  rintro ⟨x,v⟩
  apply card_le_one.mpr
  have own (i : otherIndices j) (h : 0 < (fixedComponent G P j a i).mass (x,v)) :
      0 < (vertexResample P i.val).mass (x,v) := by
    unfold fixedComponent at h
    split at h
    · exact h
    · exact color_support_subset G P _ _ _ _ h
  have resolve (i l : otherIndices j) (hi : i ≠ a) (hz : 0 < (fixedComponent G P j a i).mass (x,v))
      (hy : 0 < (fixedComponent G P j a l).mass (x,v)) : i = l := by
    by_contra ne
    have c : 0 < (colorResample G P i.val j).mass (x,v) := by simpa [fixedComponent,hi] using hz
    exact claim5_5 G valid (mem_erase.mp i.prop).1 (fun e => ne (Subtype.ext e))
      (mem_erase.mp l.prop).1.symm x v c (own l hy)
  intro i hi l hl
  by_cases ia : i = a
  · by_cases la : l = a
    · exact ia.trans la.symm
    · exact (resolve l i la (mem_filter.mp hl).2 (mem_filter.mp hi).2).symm
  · exact resolve i l ia (mem_filter.mp hi).2 (mem_filter.mp hl).2

theorem entropy_ratio {h m q c : ℝ} (hq : 0 < q) (hc : 0 < c)
    (bound : exp h * c ≤ exp m * q) : h ≤ m + log (q / c) := by
  apply exp_le_exp.mp
  rw [exp_add, exp_log (div_pos hq hc), ←mul_div_assoc]
  exact (le_div_iff₀ hc).mpr bound

/-- Claim 5.2. One unconditioned resample and the color-preserving
resamples at the other positions have pairwise disjoint supports. -/
theorem claim5_2 {P : Law (G.Sample d)} (symm : G.Symmetric P) (f : Fin k ↪ Fin d)
    (hk : 3 ≤ k) (hr : k ≤ r + 1) (j a : Fin k) (aj : a ≠ j) :
    increment G P k ≤ given P (G.vertex (f a)) (G.vertex (f j)) +
      log ((r + 2 - k : ℕ) / (r : ℝ)) := by
  let Q := coordinates P f
  let A : otherIndices j := ⟨a,mem_erase.mpr ⟨aj,mem_univ _⟩⟩
  letI : Nonempty (otherIndices j) := ⟨A⟩
  let L := fixedComponent G Q j A
  let h := increment G P k
  let q : ℝ := (r + 2 - k : ℕ)
  have qpos : 0 < q := by dsimp [q]; exact_mod_cast (by omega : 0 < r + 2 - k)
  have rpos : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have old (i) : push (L i) Prod.fst = Q := by
    dsimp [L, fixedComponent]
    split <;> exact resample_old ..
  have pairs (i) : push (L i) (fun z => (z.1 j,z.2)) = push P (G.pair (f j) (f a)) := by
    have ij := (mem_erase.mp i.prop).1
    dsimp [L, fixedComponent]
    split
    · rw [vertex_keep_pair Q ij.symm, observed_pair G f]
      exact G.pair_symmetric symm (f.injective.ne ij.symm) (f.injective.ne aj.symm)
    · rw [color_keep_pair G _ ij.symm, observed_pair G f]
      exact G.pair_symmetric symm (f.injective.ne ij.symm) (f.injective.ne aj.symm)
  obtain ⟨w,_,gain,_⟩ := extension_gain Q L (by decide : 0 < 1)
    (fixed_disjoint G (coordinates_supported G P f) j A)
  have upper := mixture_conditioned Q L old (fun x => x j) _ pairs w
  rw [observed_vertex G f] at upper
  have summed : (∑ i, exp (nats (L i) - nats Q)) ≤ exp (given P (G.vertex (f a)) (G.vertex (f j))) :=
    (by simpa using gain : _ ≤ exp (nats (mixture w L) - nats Q)).trans (exp_le_exp.mpr upper)
  have each (i : otherIndices j) :
      (if i = A then exp h else exp h / q) ≤ exp (nats (L i) - nats Q) := by
    have c := claim5_4 G symm f (mem_erase.mp i.prop).1
    by_cases eq : i = A
    · simp only [eq, if_true, L, fixedComponent]
      exact exp_le_exp.mpr (by simpa [eq, Q, h] using c.1.ge)
    · simp only [L, fixedComponent, if_neg eq]
      simpa only [exp_sub, exp_log qpos] using
        (exp_le_exp.mpr c.2 : exp (h - log q) ≤ _)
  have eqsum : (∑ i : otherIndices j, if i = A then exp h else exp h / q) =
      exp h + (k - 2 : ℕ) * (exp h / q) := by
    rw [← add_sum_erase _ _ (mem_univ A)]
    simp only [if_true]
    congr 1
    calc
      _ = ∑ _i ∈ (univ.erase A), exp h / q :=
        sum_congr rfl (fun i hi => if_neg (mem_erase.mp hi).1)
      _ = _ := by simp [otherIndices,Nat.sub_sub]
  have low := (sum_le_sum (fun i _ => each i)).trans summed
  rw [eqsum] at low
  apply entropy_ratio qpos rpos
  have eq : q + (k - 2 : ℕ) = (r : ℝ) := by
    dsimp [q]
    exact_mod_cast (by omega : r + 2 - k + (k - 2) = r)
  have bound := mul_le_mul_of_nonneg_right low qpos.le
  calc
    exp h * r = exp h * (q + (k - 2 : ℕ)) := by rw [eq]
    _ = (exp h + (k - 2 : ℕ) * (exp h / q)) * q := by field_simp
    _ ≤ _ := bound

end
end ColorfulKK.Clique
