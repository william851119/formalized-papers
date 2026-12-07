import EmptyBoxes.Preprocessing

namespace EmptyBoxes
open Finset

/-- Count independent, uniform choices of initial points of intervals. Sequences
missing a fixed target form a Cartesian power of the complement. -/
theorem uniform_samples {τ : Type*} [DecidableEq τ] (R : Finset τ) (H : τ→Finset ℕ)
    {M q K : ℕ} (hM : 0<M) (hq : 0<q)
    (density : ∀ t∈R,H t⊆range M ∧ M≤q*(H t).card)
    (cut : (1-1/(q:ℝ))^K*R.card<1) :
    ∃ f : Fin K → ℕ, (∀ i, f i<M) ∧ ∀ t∈R, ∃ i, f i∈H t := by
  classical
  let all := Fintype.piFinset (fun _ : Fin K => range M)
  let absent (t : τ) := Fintype.piFinset (fun _ : Fin K => range M \ H t)
  let bad := R.biUnion absent
  have allCount : all.card=M^K := by simp [all]
  have count (t : τ) (ht : t∈R) : (absent t).card=(M-(H t).card)^K := by
    simp [absent,card_sdiff_of_subset (density t ht).1]
  have qr : (0:ℝ)<q := by exact_mod_cast hq
  have mr : (0:ℝ)<M := by exact_mod_cast hM
  have den : (0:ℝ)<(M:ℝ)^K := pow_pos mr _
  let f := 1-1/(q:ℝ)
  have miss (t) (ht : t∈R) : ((absent t).card:ℝ) ≤ (M:ℝ)^K*f^K := by
    have num : (M:ℝ)≤(q:ℝ)*(H t).card := by exact_mod_cast (density _ ht).2
    have sub : (H t).card≤M := (card_le_card (density _ ht).1).trans_eq (card_range _)
    have b : (M:ℝ)/q ≤ (H t).card := (div_le_iff₀ qr).mpr (by linarith)
    have one : (M:ℝ)-(H t).card ≤ (M:ℝ)*f := by
      dsimp [f]; rwa [mul_sub,mul_one,mul_one_div,sub_le_sub_iff_left]
    rw [count t ht,Nat.cast_pow,Nat.cast_sub sub,←mul_pow]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (by exact_mod_cast sub)) one _
  have rest : ((R.biUnion absent).card:ℝ)≤∑ t∈R,((absent t).card:ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  have lt : bad.card<all.card := by
    rw [allCount]
    have cmp : ((R.biUnion absent).card:ℝ)<(M:ℝ)^K := calc
      _ ≤ _ := rest
      _ ≤ ∑ _t∈R,(M:ℝ)^K*f^K := sum_le_sum miss
      _ = (M:ℝ)^K*(f^K*R.card) := by simp [mul_comm,mul_left_comm]
      _ < _ := (mul_lt_mul_of_pos_left cut den).trans_eq (mul_one _)
    exact_mod_cast cmp
  obtain ⟨u,hu,hbad⟩ := exists_mem_notMem_of_card_lt_card lt
  refine ⟨u,fun i => mem_range.mp (Fintype.mem_piFinset.mp hu i),?_⟩
  intro t ht
  by_contra! no
  apply hbad
  exact mem_biUnion.mpr ⟨t,ht,Fintype.mem_piFinset.mpr
    (fun i => mem_sdiff.mpr ⟨Fintype.mem_piFinset.mp hu i,no i⟩)⟩

/-- The probability argument in §3, applied to the integer-scaled representatives
that are also used by the deterministic preprocessing in §4. -/
theorem independent_samples {d : ℕ} (p : Fin d → ℕ) (hg : 16≤∏i,p i) :
    let g := ∏i,p i
    let K := ⌊900*(g:ℝ)^3*Real.log g⌋₊
    ∃ f : Fin K→ℕ, (∀ i, f i<2*g^15) ∧ ∀ z∈candidates p, ∃ i, f i∈windowsFor z := by
  let g := ∏ i,p i
  let K := ⌊900*(g:ℝ)^3*Real.log g⌋₊
  have gr : 0<g := by change 16≤g at hg; omega
  have qpos : 0<32*g^3 := by positivity
  have mpos : 0<2*g^15 := by positivity
  apply uniform_samples (candidates p) windowsFor mpos qpos
  · intro z hz
    obtain ⟨_,sep,size⟩ := mem_filter.mp hz
    exact ⟨filter_subset _ _,claim10 _ _ sep size⟩
  · have cnt : ((candidates p).card:ℝ) ≤ (g:ℝ)^28 := by
      exact_mod_cast ((candidates p).card_le_univ.trans (claim9 p hg))
    have q : (1:ℝ)≤(32*g^3:ℕ) := by exact_mod_cast qpos
    have fac : 0≤1-1/((32*g^3:ℕ):ℝ) := by rw [sub_nonneg,div_le_one (by positivity)]; exact q
    apply (mul_le_mul_of_nonneg_left cnt (pow_nonneg fac K)).trans_lt
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using sample_estimate hg

end EmptyBoxes
