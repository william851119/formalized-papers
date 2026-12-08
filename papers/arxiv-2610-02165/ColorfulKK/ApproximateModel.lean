import ColorfulKK.StabilityTriples

namespace ColorfulKK.Triangle
open CliquePowers CliquePowers.Entropy EntropyTuran.Mixture EntropyTuran.Tents Finset Real Stability
open scoped Classical
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I] {r : ℕ} (G : Graph V r) (P : Law (Ω G))

structure ModelEstimates (H : Graph I r) (A : I→Law V) (D : ℝ) : Prop where
  num : Fintype.card I=(r-1)^2
  disjoint : ∀i j,i≠j→Disjoint (support (A i)) (support (A j))
  complete : ∀i j,i≠j→(H.color i j).isSome=true
  single : tv (push P (G.vertex 0)) (modelSingle A)≤D
  diagonal : tv (sourcePair G P) (modelDiagonal A)≤D
  distinct : tv (push P (G.pair 0 1)) (modelPair A)≤D
  avg : averageWrong G H A≤D
  perPair : ∀i j,i≠j→wrongColor G H A i j≤(Fintype.card I:ℝ)*((Fintype.card I-1:ℕ):ℝ)*D
  colored : tv (push P (colorView G)) (modelColor H A)≤D
  tail : tv (push (tailMix G P) (tripleView G)) (modelTriple H A false)≤D
  sameColor : tv (push (extension G P 1) (tripleView G)) (modelTriple H A true)≤D

theorem approximate_model (sym : G.Symmetric P) (s : Scale r (slack G P)) :
    ∃a : Ω G,0<P.mass a ∧ ∃H : Graph (SplitCell G a) r,
      ModelEstimates G P H (splitLaws G P a) (2000*(r:ℝ)^2*sqrt (slack G P)) := by
  obtain ⟨a,pa,disj,same⟩ := lemma6_25 G P sym s
  let A := splitLaws G P a
  let I := SplitCell G a
  have hr := s.colors
  have spos : 0<r := by omega
  let H := majority spos G A
  let e := (r:ℝ)^2*sqrt (slack G P)
  have nn : 0≤e := by dsimp [e]; positivity
  have num : Fintype.card I=(r-1)^2 := splitCell_card G hr a
  have many : 2≤Fintype.card I := by
    rw [num]
    have n : 2≤r-1 := by omega
    nlinarith [Nat.mul_le_mul n n]
  have dist := lemma6_26 G P sym s A num same
  have first := first_clone G P sym s A disj same dist
  have avg := (lemma6_28 spos G A many).trans (lemma6_27 G A many)
  have single := (lemma6_25_single G P A).trans same
  have tag := lemma6_30 G P H A
  have tail := lemma6_29 G P H A hr sym disj
  have colored := lemma6_32 G P H A hr sym many disj
  have root : sqrt (slack G P)≤e := by
    have c := s.cast
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1≤(r:ℝ)^2 by nlinarith) (sqrt_nonneg (slack G P))
  have c := s.cast
  have fee : sqrt ((4*((r:ℝ)-1)+1)*slack G P /2)≤2*e := by
    apply (sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    dsimp [e]; rw [mul_pow,mul_pow,sq_sqrt s.nonneg]
    have r4 := pow_le_pow_right₀ (show (1:ℝ)≤r by linarith) (show 1≤(2:ℕ)*2 by decide)
    have b := mul_le_mul_of_nonneg_right r4 s.nonneg
    rw [pow_one,pow_mul] at b
    nlinarith [s.nonneg,mul_nonneg (show 0≤(r:ℝ) by positivity) s.nonneg]
  change _≤2*mean _ _ at avg
  change mean _ _≤208*(r:ℝ)^2*sqrt (slack G P) at first
  change averageWrong G H A≤_ at avg
  have ac : averageWrong G H A≤416*e := by dsimp [e]; linarith
  have tc : tv (push P (colorView G)) (modelColor H A)≤584*e := by dsimp [e] at *; linarith
  have magnitude : 0≤(r:ℝ)^2*sqrt (slack G P) := nn
  refine ⟨a,pa,H,num,disj,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j ij; simp [H,majority,ij]
  · linarith
  · linarith
  · linarith
  · change averageWrong G H A≤_
    dsimp [e] at ac; linarith
  · intro i j ij
    apply (wrong_le_average G H A many i j ij).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    dsimp [e] at ac; linarith
  · dsimp [e] at tc; linarith
  · have b := s.root_half
    dsimp [e] at root; linarith
  · dsimp [e] at tc fee; linarith

end
end ColorfulKK.Triangle
