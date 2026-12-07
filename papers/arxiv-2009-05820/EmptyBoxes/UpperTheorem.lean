import EmptyBoxes.FirstStage
import EmptyBoxes.UpperEndgame

namespace EmptyBoxes
open Finset

theorem firstStage_basePrimes {d q : ℕ} (hd : 3≤d) (hq : 0<q)
    (div : 2*(∏ i,basePrime d i)^11∣q) : FirstStageAt d q := by
  have lower (i : Fin d) : 3≤basePrime d i := by have := basePrime_large hd i; omega
  have total := Finset.prod_le_prod' (s:=univ) (fun i _ => lower i)
  simp only [prod_const,card_univ,Fintype.card_fin] at total
  have sixteen : 16≤∏ i,basePrime d i :=
    (show 16≤3^(3:ℕ) by decide).trans ((Nat.pow_le_pow_right (by decide) hd).trans total)
  exact firstStage _ (basePrime_prime d) (basePrime_injective d) sixteen hq div

/-- Theorem 2. For every d≥3, n≥1, some set of at most n points
has dispersion at most 8000 d² log(d)/n. -/
theorem theorem2 {d n : ℕ} (hd : 3≤d) (hn : 0<n) :
    ∃ T : Finset (Point d), T.card≤n ∧ (∀ x∈T,inCube x) ∧
      dispersion T≤8000*(d:ℝ)^2*Real.log d/n :=
  theorem2_of_first_stage hd hn (fun _ => firstStage_basePrimes hd)

end EmptyBoxes
