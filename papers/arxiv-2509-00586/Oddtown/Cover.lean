import Oddtown.CoverEntropy
import Oddtown.CoverSelection

namespace Oddtown
open Finset Matrix
open scoped Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime] {I J : Type*} [Fintype I] [Fintype J]

private theorem cover_entropy (L : Matrix I J (ZMod p)) (distinct : Function.Injective L.col)
    {σ : ℝ} (positive : 0<σ) (columns : 0<Fintype.card J) :
    ∃ T : Finset J, admissibleOn L T σ ∧
      (log₂ (Fintype.card J)-σ-(σ+Fintype.card I)*entropy₂ (σ/(σ+Fintype.card I)))/log₂ p-1 ≤ T.card := by
  obtain ⟨T,good,count⟩ := maximal_cover L distinct positive.le
  refine ⟨T,good,?_⟩
  have pp : (1:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have lp : 0<log₂ p := Real.logb_pos (by norm_num) pp
  by_cases empty : Fintype.card I=0
  · have bound := Fintype.card_le_of_injective _ distinct
    change Fintype.card J ≤ Fintype.card (I→ZMod p) at bound
    rw [Fintype.card_fun,empty,pow_zero] at bound
    have c : Fintype.card J=1 := by omega
    rw [empty,c,Nat.cast_one,Nat.cast_zero,add_zero,div_self positive.ne']
    simp only [entropy₂,sub_self,zero_mul,mul_zero,sub_zero,log₂,Real.logb_one,neg_zero]
    have nonneg : (0:ℝ)≤T.card := by positivity
    have neg : (0-σ)/log₂ p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) lp.le
    change _ ≤ _ at neg
    dsimp only [log₂] at neg
    linarith
  · have vol := short_vector_entropy I p positive (by omega)
    have bp : 0<(shortVectors I p σ).card := card_pos.mpr ⟨0,by simpa [shortVectors] using positive.le⟩
    have br : (0:ℝ)<(shortVectors I p σ).card := by exact_mod_cast bp
    have lift : ((Fintype.card J):ℝ)≤(p:ℝ)^(T.card+1)*(shortVectors I p σ).card := by exact_mod_cast count
    have logged := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by exact_mod_cast columns) lift
    rw [Real.logb_mul (by positivity) br.ne',Real.logb_pow,Nat.cast_add,Nat.cast_one] at logged
    apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ lp).mpr
    change log₂ (Fintype.card J)≤((T.card:ℝ)+1)*log₂ p+log₂ (shortVectors I p σ).card at logged
    linarith

/-- Lemma 3.7. A matrix with distinct columns has a σ-admissible
column submatrix of the stated size. The proof also works at p=2. -/
theorem lemma3_7 (L : Matrix I J (ZMod p)) (distinct : Function.Injective L.col)
    {σ : ℝ} (positive : 0<σ) (columns : 0<Fintype.card J) :
    ∃ T : Finset J, Admissible (L.submatrix id (fun j : T => j.val)) σ ∧
      (log₂ (Fintype.card J)-σ-(σ+Fintype.card I)*entropy₂ (σ/(σ+Fintype.card I)))/log₂ p-1 ≤ T.card := by
  obtain ⟨T,good,size⟩ := cover_entropy L distinct positive columns
  exact ⟨T,submatrix_admissible good T Subset.rfl,size⟩

/-- Selection of exactly the ceiling number of columns in Lemma 3.5.
Here the threshold d/36 is real, with no integrality restriction on d. -/
theorem admissible_selection (L : Matrix I J (ZMod p)) (distinct : Function.Injective L.col)
    (odd : 3≤p) (lower : 36*log₂ p≤Fintype.card I) (upper : (Fintype.card I:ℝ)≤3*log₂ (Fintype.card J)) :
    ∃ T : Finset J, T.card=⌈(Fintype.card I:ℝ)/(12*(p:ℝ)^2*log₂ p)⌉₊ ∧
      Admissible (L.submatrix id (fun j : T => j.val)) ((Fintype.card I:ℝ)/36) := by
  let d : ℝ := Fintype.card I
  have pp : (3:ℝ)≤p := by exact_mod_cast odd
  have lp : 0<log₂ p := Real.logb_pos (by norm_num) (by linarith)
  have dp : 0<d := by change 36*log₂ p≤d at lower; linarith
  have cp : 0<Fintype.card J := by
    by_contra! h
    rw [show Fintype.card J=0 by omega,Nat.cast_zero,log₂,Real.logb_zero] at upper
    change d≤3*0 at upper
    linarith
  obtain ⟨S,good,size⟩ := cover_entropy L distinct (show 0<d/36 by positivity) cp
  have cost := entropy_one_thirty_sixth d dp
  change (log₂ (Fintype.card J)-d/36-(d/36+d)*entropy₂ (d/36/(d/36+d)))/log₂ p-1 ≤ S.card at size
  change d≤3*log₂ (Fintype.card J) at upper
  change 36*log₂ p≤d at lower
  have improved : d/(12*log₂ p)-1≤S.card := by
    apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ (by positivity)).mpr
    have main := (div_le_iff₀ lp).mp (sub_le_iff_le_add.mp size)
    nlinarith only [cost,upper,main]
  have wide : 3≤d/(12*log₂ p) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have split : d/(12*(p:ℝ)^2*log₂ p)=(d/(12*log₂ p))/(p:ℝ)^2 := by field_simp
  have cut : d/(12*(p:ℝ)^2*log₂ p) ≤ d/(12*log₂ p)-1 := by
    rw [split,div_le_iff₀ (by positivity)]
    have p2 : 9≤(p:ℝ)^2 := by nlinarith only [pp,sq_nonneg ((p:ℝ)-3)]
    nlinarith only [mul_le_mul_of_nonneg_right p2 (show 0≤d/(12*log₂ p)-1 by linarith),wide]
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (Nat.ceil_le.mpr (cut.trans improved))
  exact ⟨T,sz,submatrix_admissible good T sub⟩

end
end Oddtown
