import TightJoints.SetTheory.Blowup
import KKEntropy.Questions

namespace TightJoints.SetTheory
open KKEntropy.Questions Finset Real
open scoped Classical
noncomputable section

/-- The two monochromatic four-vertex blocks and the twelve unions of
matching-color edges from the two copies of the properly colored K₄. -/
abbrev planesBase := eightEdges
abbrev jointsBase := (univ : Finset (Fin 8)).powersetCard 6

theorem two_K4_system : JointSystem (r:=1) (fun _ => 2) (fun _ => 3) 0 jointsBase (fun _ => planesBase) := by
  obtain ⟨four,_,allSix⟩ := question5_1_example
  constructor
  · intro _ E mem
    simpa [dimension] using four E mem
  · intro P hP
    have size := (mem_powersetCard.mp hP).2
    have live : P∈sixSets eightEdges := allSix.symm ▸ hP
    obtain ⟨A,ha,B,hb,C,hc,sa,sb,sc,ab,ac,bc,_⟩ := (goodSix_iff ..).mp (mem_filter.mp live).2
    let edge (i : Fin 3) := ![A,B,C] i
    have picked (i : Fin 3) : edge i∈planesBase ∧ edge i⊆P := by
      fin_cases i
      · exact ⟨ha,sa⟩
      · exact ⟨hb,sb⟩
      · exact ⟨hc,sc⟩
    refine ⟨by simpa [dimension] using size,fun a => edge a.2,fun a => ?_,?_⟩
    · obtain ⟨mem,sub⟩ := picked a.2
      exact ⟨mem,sub,by rw [card_sdiff_of_subset sub,size,four _ mem]⟩
    · rintro ⟨i,a⟩ ⟨j,b⟩ ne
      obtain rfl : i=j := Subsingleton.elim _ _
      fin_cases a <;> fin_cases b <;> first | exact False.elim (ne rfl) | exact ab | exact ac | exact bc | exact ab.symm | exact ac.symm | exact bc.symm

theorem two_K4_blowup (n : ℕ) :
    JointSystem (r:=1) (fun _ => 2) (fun _ => 3) 0 (blowup n jointsBase) (fun _ => blowup n planesBase) ∧
    (blowup n jointsBase).card=28*n^6 ∧ (blowup n planesBase).card=14*n^4 := by
  refine ⟨blowup_system two_K4_system n,?_,?_⟩
  · rw [blowup_card jointsBase (fun _ h => (mem_powersetCard.mp h).2),card_powersetCard,card_univ,Fintype.card_fin]
    rfl
  · rw [blowup_card planesBase question5_1_example.1,question5_1_example.2.1]

/-- The ratio is independent of the number of copies. Its strict excess
over the proposed constant persists as the number of flats tends to infinity. -/
theorem two_K4_ratio {n : ℕ} (hn : 0<n) :
    ((blowup n jointsBase).card:ℝ)/((blowup n planesBase).card:ℝ)^(3/2:ℝ)=Real.sqrt (2/7) := by
  obtain ⟨_,j,f⟩ := two_K4_blowup n
  rw [j,f]
  push_cast
  have pos : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  rw [show (3/2:ℝ)=3*(1/2:ℝ) by norm_num,Real.rpow_mul (by positivity),←Real.sqrt_eq_rpow]
  norm_num only [Real.rpow_ofNat]
  apply (div_eq_iff (Real.sqrt_pos.mpr (by positivity)).ne').mpr
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow (√(2/7:ℝ)),Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity)]
  ring

theorem two_K4_strict : Real.sqrt 2/3 < Real.sqrt (2/7) := by
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
  norm_num

end
end TightJoints.SetTheory
