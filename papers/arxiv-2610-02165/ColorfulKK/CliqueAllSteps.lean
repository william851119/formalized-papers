import ColorfulKK.CliqueOverlap
import ColorfulKK.CliqueStep

namespace ColorfulKK.Clique
open CliquePowers CliquePowers.Entropy EntropyTuran.Tents EntropyTuran.Mixture Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r d k : ℕ} (G : Graph V r)

/-- Claim 5.3. For four or more vertices the collection of all resamples
has overlap at most k, and each replacement vertex has the same marginal. -/
theorem claim5_3 {P : Law (G.Sample d)} (symm : G.Symmetric P) (f : Fin k ↪ Fin d)
    (hk : 4 ≤ k) (hr : k ≤ r + 1) (j : Fin k) :
    increment G P k ≤ nats (push P (G.vertex (f j))) + log ((r + 2 - k : ℕ) / (r + 1 : ℝ)) := by
  let Q := coordinates P f
  let L := component G Q
  letI : Nonempty (Fin k) := ⟨j⟩
  let h := increment G P k
  let q : ℝ := (r + 2 - k : ℕ)
  have qp : 0 < q := by dsimp [q]; exact_mod_cast (by omega : 0 < r + 2 - k)
  have kp : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have old (p) : push (L p) Prod.fst = Q := by
    dsimp [L,component]; split <;> exact resample_old ..
  have marginal (p) : push (L p) Prod.snd = push P (G.vertex (f j)) := by
    dsimp [L,component]
    split <;> exact (resample_marginal ..).trans ((observed_vertex G f p.1).trans
      (EntropyTuran.Spectral.marginal_eq symm (f p.1) (f j)))
  obtain ⟨w,_,gain,_⟩ := extension_gain Q L (by omega : 0 < k)
    (component_overlap G (coordinates_supported G P f) hk)
  have upper := mixture_unconditioned Q L old _ marginal w
  have high := gain.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr upper) kp.le)
  have each (a b : Fin k) :
      (if a = b then exp h else exp h / q) ≤ exp (nats (L (a,b)) - nats Q) := by
    by_cases eq : a = b
    · simp only [L,component,eq,if_true]
      rw [vertexResample,resample_entropy,add_sub_cancel_left]
      exact (exp_le_exp.mpr (vertex_given G symm f b).ge)
    · simp only [L,component,if_neg eq]
      simpa only [exp_sub,exp_log qp] using
        (exp_le_exp.mpr (claim5_4 G symm f eq).2 : exp (h - log q) ≤ _)
  have row (a : Fin k) : (∑ b : Fin k, if a = b then exp h else exp h / q) =
      exp h + (k - 1 : ℕ) * (exp h / q) := by
    rw [← add_sum_erase _ _ (mem_univ a)]
    simp only [if_true]
    congr 1
    calc
      _ = ∑ _b ∈ (univ.erase a), exp h / q :=
        sum_congr rfl (fun b hb => if_neg (mem_erase.mp hb).1.symm)
      _ = _ := by simp
  rw [Fintype.sum_prod_type] at high
  have low := (sum_le_sum (s:=univ) (fun a _ =>
    sum_le_sum (s:=univ) (fun b _ => each a b))).trans high
  simp only [row,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at low
  have bound := mul_le_mul_of_nonneg_right ((mul_le_mul_iff_right₀ kp).mp low) qp.le
  have eq : q + (k - 1 : ℕ) = (r : ℝ) + 1 := by
    dsimp [q]
    exact_mod_cast (by omega : r + 2 - k + (k - 1) = r + 1)
  apply entropy_ratio qp (by positivity)
  calc
    _ = exp h * (q + (k - 1 : ℕ)) := by rw [eq]
    _ = (exp h + (k - 1 : ℕ) * (exp h / q)) * q := by field_simp
    _ ≤ _ := bound

theorem vertex_entropy {P : Law (G.Sample d)} (symm : G.Symmetric P) (i : Fin d) :
    nats (push P (G.vertex i)) = faceEntropy P 1 := by
  let f : Unit ↪ Fin d := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  have h := nats_coordinates G symm f
  have inj : Function.Injective (fun x : Unit → V => x ()) := by
    intro x y e; funext u; cases u; exact e
  have eq := nats_push_inj (coordinates P f) _ inj
  unfold coordinates at eq
  rw [push_comp] at eq
  exact eq.trans (by simpa [coordinates] using h)

theorem pair_entropy {P : Law (G.Sample d)} (symm : G.Symmetric P) {i j : Fin d} (ij : i ≠ j) :
    nats (push P (G.pair i j)) = faceEntropy P 2 := by
  let f : Bool ↪ Fin d :=
    ⟨fun b => if b then j else i, by intro a b e; cases a <;> cases b <;> simp_all⟩
  have h := nats_coordinates G symm f
  have inj : Function.Injective (fun x : Bool → V => (x false,x true)) := by
    intro x y e; funext b
    cases b
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  have eq := nats_push_inj (coordinates P f) _ inj
  unfold coordinates at eq
  rw [push_comp] at eq
  exact eq.trans (by simpa [coordinates] using h)

theorem full_entropy {P : Law (G.Sample d)} (symm : G.Symmetric P) :
    nats P = faceEntropy P d := by
  have h := nats_coordinates G symm (Function.Embedding.refl (Fin d))
  exact (nats_push_inj P Ordered.tuple Ordered.tuple_distinguishes).symm.trans
    (by simpa [coordinates] using h)

end
end ColorfulKK.Clique
