import GraphPolyNormal.Criteria
import GraphPolyNormal.SpectralRows
import GraphPolyNormal.ChromaticPolynomial
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

namespace GraphPolyNormal.Graphs
open SimpleGraph Polynomial Matrix Filter Asymptotics
open scoped Classical
noncomputable section

private theorem matrix_normal {V : ℕ→Type*} [∀ n,Fintype (V n)] [∀ n,DecidableEq (V n)]
    (A : (n:ℕ)→Matrix (V n) (V n) ℝ) (Z : (n:ℕ)→Matrix (V n) (V n) ℤ)
    (intg : ∀n,(Z n).map (Int.castRingHom ℝ)=A n) (pos : ∀n,(A n).PosSemidef)
    (s : ℕ→ℕ) (count : ∀n,nonzeroCount (A n).charpoly=s n)
    (live : ∀ᶠ n in atTop,0<s n) (small : (fun n=>(A n).trace) =o[atTop] (fun n=>(s n:ℝ)^2)) :
    Normal (fun n=>unsignedRow (A n).charpoly) := by
  apply theorem4_1 _ (fun n=>(A n).charpoly_monic) (fun n=>(pos n).isHermitian.splits_charpoly)
      (fun n=>natural_spectral (Z n) (A n) (intg n) (pos n))
  · simpa only [count] using live
  · simp only [count]
    refine small.congr' ?_ (EventuallyEq.refl ..)
    filter_upwards [live] with n h
    rw [←count n] at h
    unfold nonzeroCount at h
    have hp : 0<(unsignedRow (A n).charpoly).natDegree := by rw [unsignedRow_degree]; omega
    rw [←spectral_next _ (pos n).isHermitian,nextCoeff_of_natDegree_pos hp,unsignedRow_degree]

variable {V : ℕ→Type*} [∀n,Fintype (V n)] [∀n,DecidableEq (V n)] (G : (n:ℕ)→SimpleGraph (V n))
variable [∀n,DecidableRel (G n).Adj]

abbrev order (_G : SimpleGraph W) [Fintype W] := Fintype.card W
abbrev rankSize (G : SimpleGraph W) [Fintype W] := order G-Nat.card G.ConnectedComponent
abbrev signlessRank (G : SimpleGraph W) [Fintype W] := order G-Nat.card (bipComponents G)

theorem theorem4_2 (live : ∀ᶠ n in atTop,0<rankSize (G n))
    (small : (fun n=>((G n).edgeFinset.card:ℝ)) =o[atTop] (fun n=>(rankSize (G n):ℝ)^2)) :
    Normal (fun n=>unsignedRow ((G n).lapMatrix ℝ).charpoly) := by
  apply matrix_normal _ (fun n=>(G n).lapMatrix ℤ) (fun n=>lap_integral (G n)) (fun n=>(G n).posSemidef_lapMatrix ℝ)
      (fun n=>rankSize (G n)) (fun n=>by simp [nonzeroCount,rankSize,order,lap_zero]) live
  simpa only [lap_trace] using small.const_mul_left (2:ℝ)

theorem theorem4_3 (live : ∀ᶠ n in atTop,0<signlessRank (G n))
    (small : (fun n=>((G n).edgeFinset.card:ℝ)) =o[atTop] (fun n=>(signlessRank (G n):ℝ)^2)) :
    Normal (fun n=>unsignedRow (signless (G n) ℝ).charpoly) := by
  apply matrix_normal _ (fun n=>signless (G n) ℤ) (fun n=>signless_integral (G n)) (fun n=>signless_pos (G n))
      (fun n=>signlessRank (G n)) (fun n=>by simp [nonzeroCount,signlessRank,order,signless_zero]) live
  simpa only [signless_trace] using small.const_mul_left (2:ℝ)

theorem theorem4_4 (split : ∀n,(Chromatic.polynomial (G n)).Splits)
    (live : ∀ᶠ n in atTop,0<rankSize (G n))
    (small : (fun n=>((G n).edgeFinset.card:ℝ)) =o[atTop] (fun n=>(rankSize (G n):ℝ)^2)) :
    Normal (fun n=>unsignedRow (Chromatic.polynomial (G n))) := by
  let P n := Chromatic.polynomial (G n)
  have spec (n) := Chromatic.polynomial_data (G n)
  have count (n) : nonzeroCount (P n)=rankSize (G n) := by
    rw [nonzeroCount,Chromatic.zero_multiplicity,(spec n).degree]
  apply theorem4_1 _ (fun n=>(spec n).monic) split (fun n k=>by
    rw [unsignedRow_coeff,(spec n).degree]; exact (spec n).natural k)
  · simpa only [←count,P] using live
  · change (fun n=>(unsignedRow (P n)).coeff ((P n).natDegree-1)) =o[atTop] _
    simp only [show ∀n,nonzeroCount (Chromatic.polynomial (G n))=rankSize (G n) from count]
    refine small.congr' ?_ (EventuallyEq.refl ..)
    filter_upwards [live] with n h
    have hp : 0<(P n).natDegree := by rw [(spec n).degree]; exact lt_of_lt_of_le h (Nat.sub_le ..)
    rw [unsignedRow_coeff_of_le _ (Nat.sub_le ..),show (P n).natDegree-((P n).natDegree-1)=1 by omega,
      pow_one,←nextCoeff_of_natDegree_pos hp,(spec n).next,Nat.card_eq_fintype_card,SimpleGraph.card_edgeSet]; ring

theorem connected_rank {W : Type*} [Fintype W] (H : SimpleGraph W) (h : H.Connected) :
    rankSize H=Fintype.card W-1 := by
  haveI := h.preconnected.subsingleton_connectedComponent
  haveI := h.nonempty
  haveI : Nonempty H.ConnectedComponent := inferInstance
  letI : Unique H.ConnectedComponent := uniqueOfSubsingleton (Classical.choice ‹Nonempty _›)
  simp [rankSize,order]

theorem corollary4_1 (conn : ∀n,(G n).Connected) (nontriv : ∀ᶠ n in atTop,2≤order (G n))
    (small : (fun n=>((G n).edgeFinset.card:ℝ)) =o[atTop] (fun n=>(order (G n):ℝ)^2)) :
    Normal (fun n=>unsignedRow ((G n).lapMatrix ℝ).charpoly) := by
  apply theorem4_2 G
  · filter_upwards [nontriv] with n h; rw [connected_rank _ (conn n)]; exact Nat.sub_pos_of_lt h
  · apply small.trans_isBigO
    apply isBigO_iff.mpr ⟨4,?_⟩
    filter_upwards [nontriv] with n h
    rw [connected_rank _ (conn n)]
    simp only [Real.norm_eq_abs,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]
    change 2≤Fintype.card (V n) at h
    change (Fintype.card (V n):ℝ)^2≤4*((Fintype.card (V n)-1:ℕ):ℝ)^2
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    have le : (2:ℝ)≤Fintype.card (V n) := by exact_mod_cast h
    nlinarith [sq_nonneg ((Fintype.card (V n):ℝ)-2)]

theorem corollary4_2 (tree : ∀n,(G n).IsTree) (grows : Tendsto (fun n=>order (G n)) atTop atTop) :
    Normal (fun n=>unsignedRow ((G n).lapMatrix ℝ).charpoly) := by
  apply corollary4_1 G (fun n=>(tree n).connected) (grows.eventually_ge_atTop 2)
  have growR := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp grows
  have rate := (isLittleO_pow_pow_atTop_of_lt (𝕜:=ℝ) one_lt_two).comp_tendsto growR
  apply IsBigO.trans_isLittleO (g:=fun n=>(order (G n):ℝ)) _ (by simpa [Function.comp_def] using rate)
  apply isBigO_iff.mpr ⟨1,?_⟩
  filter_upwards with n
  have h := (tree n).card_edgeFinset
  simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _),one_mul]
  exact_mod_cast (show (G n).edgeFinset.card≤order (G n) by change _≤Fintype.card (V n); omega)

end
end GraphPolyNormal.Graphs
