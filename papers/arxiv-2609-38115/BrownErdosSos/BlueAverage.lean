import BrownErdosSos.ColorPattern
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace BrownErdosSos.Packing
open Finset EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section

theorem mean_indicator {Ω : Type*} [Fintype Ω] (P : Law Ω) (event : Ω→Prop) :
    mean P (fun c=>indicator (event c))=prob P event := by
  simp [mean,indicator,prob,mul_ite]

theorem mean_blue_card {W : Type*} [Fintype W] [DecidableEq W] (t : ℕ) (p : ℝ) (hp : 0≤p) (hq : p≤1) :
    mean (iidBits p hp hq (Finset W)) (fun c=>(colorFamily t c).card)=
      (Fintype.card W).choose t*p := by
  classical
  let P := iidBits p hp hq (Finset W)
  let U := (univ : Finset W).powersetCard t
  have term (z : Finset W) : mean P (fun c=>indicator (c z=1))=p := by
    simpa [P,matchesPattern,bitMass] using mean_pattern p hp hq {z} (fun _=>1)
  have count (c : Finset W→Bit) : ((colorFamily t c).card:ℝ)=∑z∈U,indicator (c z=1) := by
    unfold colorFamily
    rw [natCast_card_filter]
    apply sum_congr rfl
    intro z _
    by_cases hz : c z=1 <;> simp [indicator,hz]
  change mean P _=_
  simp only [mean,count,mul_sum]
  rw [sum_comm]
  change ∑z∈U,mean P (fun c=>indicator (c z=1))=_
  simp [term,U]

/-- If bad outcomes have probability less than δ, some good coloring retains
at least a p−δ fraction of the ambient t-sets. -/
theorem choose_coloring {W : Type*} [Fintype W] [DecidableEq W] (t : ℕ) (p δ : ℝ) (hp : 0≤p) (hq : p≤1)
    (gap : δ≤p) (fits : t≤Fintype.card W) (bad : (Finset W→Bit)→Prop)
    (rare : prob (iidBits p hp hq (Finset W)) bad<δ) :
    ∃c,¬bad c ∧ (p-δ)*((Fintype.card W).choose t:ℝ)≤(colorFamily t c).card := by
  classical
  let P := iidBits p hp hq (Finset W)
  let M : ℝ := (Fintype.card W).choose t
  have pos : 0<M := by dsimp [M]; exact_mod_cast Nat.choose_pos fits
  by_contra! fail
  have bound (c : Finset W→Bit) :
      ((colorFamily t c).card:ℝ)≤(p-δ)*M+indicator (bad c)*M := by
    by_cases b : bad c
    · simp only [indicator,if_pos b,one_mul]
      have all : ((colorFamily t c).card:ℝ)≤M := by
        dsimp only [M]
        have raw : (colorFamily t c).card≤((univ : Finset W).powersetCard t).card :=
          card_le_card (filter_subset _ _)
        exact_mod_cast (raw.trans_eq (by simp) : (colorFamily t c).card≤(Fintype.card W).choose t)
      linarith [mul_nonneg (sub_nonneg.mpr gap) pos.le]
    · simpa [indicator,b,M] using (fail c b).le
  have total := sum_le_sum (s:=univ) fun c _=>mul_le_mul_of_nonneg_left (bound c) (P.nonneg c)
  change mean P (fun c=>(colorFamily t c).card)≤_ at total
  rw [mean_blue_card] at total
  simp only [mul_add,←mul_assoc,sum_add_distrib,←sum_mul,P.total,one_mul] at total
  change M*p≤(p-δ)*M+mean P (fun c=>indicator (bad c))*M at total
  rw [mean_indicator] at total
  linarith [mul_lt_mul_of_pos_right rare pos]

end
end BrownErdosSos.Packing
