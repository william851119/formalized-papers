import AlmostNets.RadixChoice
import AlmostNets.PolynomialCRT

namespace AlmostNets
open Polynomial

theorem choose_coprime_radices (q d : ℕ) [Fact q.Prime] (hd : 2≤d) :
    ∃ p : Fin d → Radix q (radixDegree q d), CoprimeRadices p := by
  have ht := (radix_degree_bounds q d (Fact.out (p:=q.Prime)).two_le hd).1
  obtain ⟨f,spec⟩ := exists_coordinate_radices q d hd
  let p (i : Fin d) : Radix q (radixDegree q d) := ⟨f i,(spec i).1.ne_zero,(spec i).2.2,by omega⟩
  refine ⟨p,fun {i j} neq ↦ ?_⟩
  apply ((spec i).2.1.isCoprime_or_dvd (f j)).resolve_right
  intro div
  exact neq (f.injective (eq_of_monic_of_associated (spec i).1 (spec j).1 ((spec i).2.1.associated_of_dvd (spec j).2.1 div)))

theorem sampling_dimension {q d : ℕ} (hq : 2≤q) (hd : 2≤d) : d≤q^radixDegree q d := by
  have large := (radix_degree_bounds q d hq hd).2.2
  have qd : d≤q*d := Nat.le_mul_of_pos_left d (by omega)
  exact qd.trans ((Nat.le_self_pow (by decide) _).trans large)

end AlmostNets
