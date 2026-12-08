import EvenDegeneracy.FlexibleRates

namespace EvenDegeneracy.UW.Prefix
open Finset Real Random Asymptotics CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s n : ℕ} {b p r : ℝ} (F : Prefix V s)

private theorem bias_of_scale (extra : Bool) (P : Finset V) (size : Fintype.card V=n)
    (one : 1≤(n:ℝ)) (hp : 0≤p) (hq : p≤1) (grid : r*(n:ℝ)^b≤(F.grid extra).eta) :
    F.queryError extra P p≤flexibleBias b r (pStar p) n :=
  flexible_row_bias one (le_min hp (sub_nonneg.mpr hq)) (by simpa only [size] using F.row_count extra P) grid

theorem pivot_bound_of_scale (A P : Finset V) (hp : 0≤p) (hq : p≤1) (size : Fintype.card V=n) (one : 1≤(n:ℝ))
    (grid : r*(n:ℝ)^b≤(F.grid false).eta) (bias : 32*(n:ℝ)*flexibleBias b r (pStar p) n≤1)
    (covers : ∀v∈F.targets,v∈P) (aP : A⊆P) (disj : Disjoint P F.W) (u : V) (new : u∉P) (off : u∉F.W)
    (initial : 0<prob (graphLaw V p hp hq) (fun G => revealed A G=revealed A F.G))
    (pos : 0<prob (partiallyRevealed p hp hq A (revealed A F.G) initial) (F.sameRecord A P)) (d : Bit) :
    prob (condition (partiallyRevealed p hp hq A (revealed A F.G) initial) (F.sameRecord A P) pos)
      (fun G => edgeParity G (star u F.left)=d) ≤ 1/2+2*flexibleBias b r (pStar p) n := by
  have estimate := F.bias_of_scale false (insert u P) size one hp hq grid
  have nonneg : 0≤F.queryError false (insert u P) p := by unfold queryError; positivity
  obtain ⟨small,_,upper,_⟩ := row_probabilities one nonneg estimate bias
  exact (F.claim4_8 A P hp hq covers aP disj u new off (by linarith) initial pos d).trans upper

theorem fail_bound_of_scale (A P : Finset V) (hp : 0≤p) (hq : p≤1) (size : Fintype.card V=n) (one : 1≤(n:ℝ))
    (grid : r*(n:ℝ)^b≤(F.grid true).eta) (bias : 32*(n:ℝ)*flexibleBias b r (pStar p) n≤1)
    (covers : ∀v∈F.targets,v∈P) (aP : A⊆P) (disj : Disjoint P F.W) (u : V) (off : u∉F.W) (alive : u∈F.left)
    (block : r*(n:ℝ)^b≤F.current.card)
    (initial : 0<prob (graphLaw V p hp hq) (fun G => revealed A G=revealed A F.G))
    (pos : 0<prob (partiallyRevealed p hp hq A (revealed A F.G) initial) (F.sameRecord A P)) :
    prob (condition (partiallyRevealed p hp hq A (revealed A F.G) initial) (F.sameRecord A P) pos)
      (fun G => (round G F.B F.hs F.left F.order.length u).move=.failed) ≤4*exp (-(p*r/2*(n:ℝ)^b)) := by
  have estimate := F.bias_of_scale true P size one hp hq grid
  have nonneg : 0≤F.queryError true P p := by unfold queryError; positivity
  obtain ⟨small,_,_,factor⟩ := row_probabilities one nonneg estimate bias
  apply (F.claim4_10 A P hp hq covers aP disj u off alive (by linarith) initial pos).trans
  have edge : (1-p/2)^F.current.card≤exp (-(p*r/2*(n:ℝ)^b)) := calc
    _ ≤ (exp (-p/2))^F.current.card := pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-p/2)]) _
    _ = _ := (exp_nat_mul _ _).symm
    _ ≤ _ := exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left block hp])
  exact mul_le_mul factor edge (pow_nonneg (by linarith) _) (by norm_num)

end
end EvenDegeneracy.UW.Prefix
