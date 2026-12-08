import CliquePowers.EntropyBits

namespace EntropyTuran.Mixture
open CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]

/-- The selector and the resulting observation in Definition 3.7. -/
def joint (w : Law ι) (X : ι → Law α) : Law (ι × α) where
  mass z := w.mass z.1 * (X z.1).mass z.2
  nonneg _ := mul_nonneg (w.nonneg _) ((X _).nonneg _)
  total := by simp [Fintype.sum_prod_type, ← mul_sum, Law.total]

def mixture (w : Law ι) (X : ι → Law α) : Law α := push (joint w X) Prod.snd

theorem mixture_mass (w : Law ι) (X : ι → Law α) (x : α) :
    (mixture w X).mass x = ∑ i, w.mass i * (X i).mass x := by
  simp [mixture, push_mass, Fintype.sum_prod_type, joint]

theorem push_mixture (w : Law ι) (X : ι → Law α) (f : α → β) :
    push (mixture w X) f = mixture w (fun i => push (X i) f) := by
  apply Law.ext_mass
  intro b
  simp only [push_mass, mixture_mass, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases h : f x = b <;> simp [h]

theorem common_marginal (w : Law ι) (X : ι → Law α) (f : α → β) (Q : Law β)
    (margins : ∀ i, push (X i) f = Q) : push (mixture w X) f = Q := by
  rw [push_mixture]
  apply Law.ext_mass
  intro b
  simp only [mixture_mass, margins, ←sum_mul, w.total, one_mul]

/-- Each observation belongs to at most `a` supports (Definition 3.8). -/
def overlapAtMost (a : ℕ) (X : ι → Law α) : Prop :=
  ∀ x, (univ.filter (fun i => 0 < (X i).mass x)).card ≤ a

theorem joint_entropy (w : Law ι) (X : ι → Law α) :
    nats (joint w X) = nats w + ∑ i, w.mass i * nats (X i) := by
  simp only [nats, Fintype.sum_prod_type, joint, term_mul, sum_add_distrib,
    ←mul_sum, ←sum_mul, Law.total, one_mul]

private theorem ambiguity {a : ℕ} (w : Law ι) (X : ι → Law α) (cap : overlapAtMost a X) :
    nats (joint w X) - nats (mixture w X) ≤ log a := by
  let S (x : α) := univ.filter (fun i => 0 < (X i).mass x)
  let J := joint w X
  have possible (z : ι × α) (h : 0 < J.mass z) : z.1 ∈ S z.2 := by
    exact mem_filter.mpr ⟨mem_univ _, pos_of_mul_pos_right h (w.nonneg _ )⟩
  have bound := given_le_fiber J Prod.snd Prod.fst S possible
  have obs : nats (push J (fun z => (z.2,z.1))) = nats J :=
    nats_push_inj J _ Prod.swap_injective
  rw [given,obs] at bound
  apply bound.trans
  calc
    _ ≤ ∑ z, J.mass z * log a := by
      apply sum_le_sum
      intro z _
      rcases (J.nonneg z).eq_or_lt with hz | hz
      · simp [←hz]
      · have hp := card_pos.mpr (show (S z.2).Nonempty from ⟨_, possible z hz⟩)
        exact mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr hp)
          (Nat.cast_le.mpr (cap _))) hz.le
    _ = log a := by rw [←sum_mul,J.total,one_mul]

/-- Lemma 3.9. The sampling probabilities are proportional to the entropy
powers of the individual laws. -/
theorem lemma3_9 [Nonempty ι] {a : ℕ} (ha : 0 < a) (X : ι → Law α) (cap : overlapAtMost a X) :
    ∃ w : Law ι, (∀ i, w.mass i = exp (nats (X i)) / ∑ j, exp (nats (X j))) ∧
      ∑ i, exp (nats (X i)) ≤ a * exp (nats (mixture w X)) := by
  let Z := ∑ i, exp (nats (X i))
  have hZ : 0 < Z := sum_pos (fun i _ => exp_pos _) univ_nonempty
  let w : Law ι := ⟨fun i => exp (nats (X i)) / Z, fun _ => (div_pos (exp_pos _) hZ).le,
    by simp only [div_eq_mul_inv, ←sum_mul]; exact mul_inv_cancel₀ hZ.ne'⟩
  refine ⟨w, fun _ => rfl, ?_⟩
  have part (i : ι) : term (w.mass i) + w.mass i * nats (X i) = w.mass i * log Z := by
    have h : log (w.mass i) = nats (X i) - log Z := by
      change log (exp _ / Z) = _
      rw [log_div (exp_pos _).ne' hZ.ne',log_exp]
    rw [term,h]
    ring
  have eq : nats (joint w X) = log Z := by
    rw [joint_entropy, nats, ←sum_add_distrib]
    simp only [part, ←sum_mul, w.total, one_mul]
  have lo := ambiguity w X cap
  rw [eq] at lo
  have h := exp_le_exp.mpr (show log Z ≤ log a + nats (mixture w X) by linarith)
  rwa [exp_log hZ, exp_add, exp_log (Nat.cast_pos.mpr ha)] at h

theorem lemma3_9_bits [Nonempty ι] {a : ℕ} (ha : 0 < a) (X : ι → Law α) (cap : overlapAtMost a X) :
    ∃ w : Law ι, ∑ i, (2:ℝ) ^ bits (X i) ≤ a * (2:ℝ) ^ bits (mixture w X) := by
  obtain ⟨w,_,h⟩ := lemma3_9 ha X cap
  exact ⟨w, by simpa only [bits,two_rpow_bits] using h⟩

end
end EntropyTuran.Mixture
