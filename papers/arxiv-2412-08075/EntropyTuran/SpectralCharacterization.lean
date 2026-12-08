import EntropyTuran.SpectralUpper
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

namespace EntropyTuran.Spectral
open CliquePowers CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {A : Finset (Finset V)} {k : ℕ}

private theorem score_continuous (k : ℕ) (p : ℝ) :
    Continuous (variableScore (A:=A) k p) := by
  have T : Continuous term := by
    change Continuous (fun x : ℝ=> -(x*log x))
    simpa only [negMulLog_def,neg_mul] using continuous_negMulLog
  apply Continuous.sub
  · exact continuous_finsetSum _ fun e _=>T.comp (continuous_apply e)
  · apply Continuous.const_mul
    apply continuous_finsetSum
    intro v _
    apply T.comp
    apply Continuous.div_const
    apply continuous_finsetSum
    intro e _
    by_cases yes : v∈e.val
    · simpa only [if_pos yes] using continuous_apply e
    · simp only [if_neg yes]; exact continuous_const

/-- Compactness of the unordered-edge probability simplex gives an entropy
maximizer independently of either side of the variational identity. -/
theorem compact_maximizer (uniform : Uniform A k) (p : ℝ) (i : Fin k) [Nonempty (Edge A k)] :
    ∃ P : Law (Edge A k),Maximizes p i P := by
  let e := (Classical.arbitrary (Edge A k)).1
  have nonempty : (stdSimplex ℝ (↥A)).Nonempty := ⟨_,single_mem_stdSimplex ℝ e⟩
  obtain ⟨x,hx,h⟩ := (isCompact_stdSimplex ℝ (↥A)).exists_isMaxOn nonempty (score_continuous k p).continuousOn
  let q : Law ↥A := ⟨x,hx.1,hx.2⟩
  refine ⟨orderLaw uniform q,orderLaw_symmetric uniform q,?_⟩
  intro P symm
  have restore := orderLaw_edgeLaw uniform P symm
  calc
    _ = logScore p i (orderLaw uniform (edgeLaw P)) := congrArg (logScore p i) restore.symm
    _ ≤ _ := by
      rw [score_orderLaw,score_orderLaw]
      exact add_le_add_right (h (show (edgeLaw P).mass∈stdSimplex ℝ (↥A) from ⟨(edgeLaw P).nonneg,(edgeLaw P).total⟩)) _

/-- Proposition 5.4 via the two optimizers and the source's Lagrange-multiplier
proof. Both maximizers are constructed independently by compactness. -/
theorem proposition5_4_source (uniform : Uniform A k) {p : ℝ} (hp : 0<p) (i : Fin k) :
    entropyRadius A p i=radius A k p := by
  cases isEmpty_or_nonempty (Edge A k) with
  | inl empty => exact proposition5_4 A hp i
  | inr ne =>
    obtain ⟨P,opt⟩ := compact_maximizer uniform p i
    have ent : entropyRadius A p i=exp (logScore p i P) := IsGreatest.csSup_eq
      ⟨Or.inr ⟨P,opt.1,rfl⟩,by
        rintro _ (rfl|⟨Q,hQ,rfl⟩)
        · exact (exp_pos _).le
        · exact exp_le_exp.mpr (opt.2 Q hQ)⟩
    obtain ⟨x,hx,z,bound⟩ := exists_max_coordinates A hp i
    have rad : radius A k p=polynomial A k x := IsGreatest.csSup_eq
      ⟨Or.inr ⟨x,hx,rfl⟩,by
        rintro _ (rfl|⟨y,hy,rfl⟩)
        · exact z.le
        · exact bound y hy⟩
    rw [ent,rad]
    apply le_antisymm
    · exact (upper_via_multiplier uniform hp i P opt).trans (bound _ (coordinates_normalized _ hp))
    · exact (exp_log z).symm.trans_le (exp_le_exp.mpr
        ((productLaw_lower hp hx z i).trans (opt.2 _ (productLaw_symmetric x hx.1 z))))

end
end EntropyTuran.Spectral
