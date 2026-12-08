import ColorfulKK.CliqueAllSteps

namespace ColorfulKK.Clique
open CliquePowers.Entropy EntropyTuran.Tents Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r d : ℕ} (G : Graph V r)

private def cost (r m : ℕ) : ℝ :=
  ∑ s ∈ range (m - 2), (2 * log (r - 1 - s : ℕ) - log r - log (r + 1 : ℝ))

private theorem step_bounds {P : Law (G.Sample d)} (symm : G.Symmetric P)
    (hr : d ≤ r + 1) {m : ℕ} (hm : 3 ≤ m) (fit : m ≤ d) :
    increment G P m ≤ faceEntropy P 2 - faceEntropy P 1 + log (r + 2 - m : ℕ) - log r ∧
    (4 ≤ m → increment G P m ≤ faceEntropy P 1 + log (r + 2 - m : ℕ) - log (r + 1 : ℝ)) := by
  let a : Fin m := ⟨1,by omega⟩
  let j : Fin m := ⟨0,by omega⟩
  let f := Fin.castLEEmb fit
  have aj : a ≠ j := by intro e; have := congrArg Fin.val e; simp [a,j] at this
  have rp : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have pos : 0 < ((r + 2 - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r + 2 - m)
  have h2 := claim5_2 G symm f hm (by omega) j a aj
  change _ ≤ (nats (push P (G.pair (f j) (f a))) - nats (push P (G.vertex (f j)))) + _ at h2
  rw [pair_entropy G symm (f.injective.ne aj.symm), vertex_entropy G symm,
    log_div pos.ne' rp.ne'] at h2
  refine ⟨by linarith, fun h4 => ?_⟩
  have h1 := claim5_3 G symm f h4 (by omega) j
  rw [vertex_entropy G symm, log_div pos.ne' (by positivity)] at h1
  linarith

private theorem accumulated {P : Law (G.Sample d)} (symm : G.Symmetric P)
    (hd : 4 ≤ d) (hr : d ≤ r + 1) {m : ℕ} (hm : 4 ≤ m) (fit : m ≤ d) :
    2 * faceEntropy P m ≤ m * faceEntropy P 2 + cost r m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have a := (step_bounds G symm hr (le_refl 3) (by omega)).1
    have b := (step_bounds G symm hr (by decide : 3 ≤ 4) hd).2 (le_refl 4)
    have h3 : r + 2 - 3 = r - 1 := by omega
    have h4 : r + 2 - 4 = r - 2 := by omega
    simp only [increment,h3,h4] at a b
    change faceEntropy P 3 - faceEntropy P 2 ≤ _ at a
    change faceEntropy P 4 - faceEntropy P 3 ≤ _ at b
    have hr2 : r - 1 - 1 = r - 2 := by omega
    simp [cost,sum_range_succ,hr2]
    linarith
  | succ n hn ih =>
    have prev := ih (by omega)
    obtain ⟨a,b⟩ := step_bounds G symm hr (by omega : 3 ≤ n+1) fit
    have b := b (by omega)
    have count : n + 1 - 2 = (n - 2) + 1 := by omega
    have q : r + 2 - (n + 1) = r - 1 - (n - 2) := by omega
    simp only [increment,Nat.add_sub_cancel,q] at a b
    simp only [cost,count,sum_range_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at *
    linarith

private theorem cost_eq (hr : d ≤ r + 1) (hd : 4 ≤ d) :
    cost r d = log ((∏ s ∈ range (d-2), ((r - 1 - s : ℕ) : ℝ)^2) /
      ((r : ℝ) * (r+1))^(d-2)) := by
  have rp : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have pos s (h : s ∈ range (d-2)) : 0 < ((r - 1 - s : ℕ) : ℝ) := by
    have := mem_range.mp h
    exact_mod_cast (by omega : 0 < r - 1 - s)
  rw [log_div (prod_pos (fun s hs => pow_pos (pos s hs) 2)).ne' (by positivity)]
  rw [log_prod (fun s hs => (pow_pos (pos s hs) 2).ne'),log_pow,log_mul rp.ne' (by positivity)]
  simp only [log_pow, Nat.cast_ofNat, cost, sum_sub_distrib, sum_const,card_range,nsmul_eq_mul]
  ring

/-- Theorem 5.1. Entropic bound for properly colored cliques with d ≥ 4.
Here H is in nats. Dividing both sides by log 2 gives the bit convention. -/
theorem theorem5_1 {P : Law (G.Sample d)} (symm : G.Symmetric P)
    (hd : 4 ≤ d) (hr : d ≤ r+1) {i j : Fin d} (ij : i ≠ j) :
    2 * nats P ≤ d * nats (push P (G.pair i j)) +
      log ((∏ s ∈ range (d-2), ((r - 1 - s : ℕ) : ℝ)^2) / ((r : ℝ) * (r+1))^(d-2)) := by
  rw [full_entropy G symm,pair_entropy G symm ij,←cost_eq hr hd]
  exact accumulated G symm hd hr hd le_rfl

end
end ColorfulKK.Clique
