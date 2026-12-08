import KKEntropy.HigherFaces

namespace KKEntropy.Higher
open Finset Real CliquePowers CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The exact colored-simplex consequence of Yu–Zhao, Theorem 3.2. Choosing
a uniform random order of each rainbow simplex gives an independent proof. -/
theorem colored_factorial {k : ℕ} (hk : 0<k) (C : Coloring V (k+1)) :
    ((cliques C).card:ℝ)^k ≤ ((k+1).factorial:ℝ) * ∏ i : Fin (k+1),((edges C i).card:ℝ) := by
  classical
  by_cases ne : (cliques C).Nonempty
  · let oe := Ordered.inhabited ne (cliques_uniform C)
    let P := Ordered.law oe
    let f (i : Fin (k+1)) : ℝ := log (edges C i).card
    let L : ℝ := log (k+1).factorial
    have ent : nats (push P Ordered.tuple) = L + log (cliques C).card := by
      rw [nats_push_inj _ _ Ordered.tuple_distinguishes,Ordered.nats_law,Ordered.card (cliques_uniform C),
        Nat.cast_mul,log_mul (by positivity) (Nat.cast_ne_zero.mpr (card_pos.mpr ne).ne')]
    have om := theorem2_5 P (@Ordered.tuple V (cliques C) (k+1))
    rw [ent, Nat.add_one_sub_one] at om
    have all := om.trans (sum_le_sum (fun j _ => omit_entropy_le C P ne j))
    have row (w : Ordered (cliques C) (k+1)) :
        (∑ j, P.mass w*(L+f (faceIndex C w j))) =
           P.mass w*(((k+1:ℕ):ℝ)*L + ∑ i, f i) := by
      rw [←mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [Equiv.sum_comp (faceIndex C w)]
    change (k:ℝ)*(L+log (cliques C).card) ≤ ∑ j, ∑ w, P.mass w*(L+f (faceIndex C w j)) at all
    rw [sum_comm] at all
    simp only [row,←sum_mul,P.total,one_mul,Nat.cast_add,Nat.cast_one] at all
    have posT : 0<((cliques C).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
    have posE (i : Fin (k+1)) : 0<((edges C i).card:ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr (edge_nonempty C ne i))
    have posF : (0:ℝ)<(k+1).factorial := by positivity
    apply (log_le_log_iff (pow_pos posT k) (mul_pos posF (prod_pos fun i _ => posE i))).mp
    rw [log_pow,log_mul posF.ne' (prod_ne_zero_iff.mpr fun i _ => (posE i).ne'), log_prod (fun i _ => (posE i).ne')]
    change (k:ℝ)*log (cliques C).card ≤ L + ∑ i, f i
    linarith
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero,zero_pow hk.ne']
    positivity

theorem ratio_factorial {d : ℕ} (hd : 2≤d) (C : Coloring V d) : ratio C ≤ d.factorial := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
  let z := ∏ i : Fin (k+1), ((edges C i).card:ℝ)
  change ((cliques C).card:ℝ)^((k+1)-1)/z ≤ _
  by_cases zero : z=0
  · simp [zero]
  · have zpos : 0<z := lt_of_le_of_ne (by dsimp [z]; positivity) (Ne.symm zero)
    apply (div_le_iff₀ zpos).mpr
    simpa [z] using colored_factorial (by omega : 0<k) C

theorem ratios_bddAbove {d : ℕ} (hd : 2≤d) : BddAbove (ratios d) := by
  refine ⟨(d.factorial:ℝ),?_⟩
  rintro x ⟨V,inst,dec,C,_,rfl⟩
  exact ratio_factorial hd C

/-- Theorem 3.4. -/
theorem theorem3_4 {d : ℕ} (hd : 2≤d) : κ d ≤ d.factorial := by
  by_cases ne : (ratios d).Nonempty
  · apply csSup_le ne
    rintro x ⟨V,inst,dec,C,_,rfl⟩
    exact ratio_factorial hd C
  · rw [κ,Set.not_nonempty_iff_eq_empty.mp ne,Real.sSup_empty]
    positivity

end
end KKEntropy.Higher
