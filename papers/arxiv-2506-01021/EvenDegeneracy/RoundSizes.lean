import EvenDegeneracy.ConditionalRounds
import EvenDegeneracy.UWCounts
import EvenDegeneracy.SectionFiveSizes
import EvenDegeneracy.AsymptoticsRows

namespace EvenDegeneracy.UW.Prefix
open Finset Real Random Asymptotics CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s n : ℕ} {b p : ℝ} (F : Prefix V s)

theorem query_bias (extra : Bool) (P : Finset V) (size : Fintype.card V=n) (hp : 0≤p) (hq : p≤1)
    (ready : Ready b n) (small : b<1/2) (num : s=blocks b n)
    (side : 9*(n:ℝ)/20≤F.W.card) (reserve : F.W.card/(s+1)≤F.reserve.card) :
    F.queryError extra P p≤rowBias b (pStar p) n := by
  apply raw_error_le (le_min hp (sub_nonneg.mpr hq)) ready.one (by simpa only [size] using F.row_count extra P)
  rw [(F.grid extra).eta_eq]
  change _≤((min (min s F.reserve.card) (F.reserve.card.choose 2):ℕ):ℝ)
  simpa only [←num] using ready.grid_lower small side (num ▸ reserve)

variable (hp : 0≤p) (hq : p≤1) (size : Fintype.card V=n) (ready : Ready b n) (small : b<1/2)
  (num : s=blocks b n) (side : 9*(n:ℝ)/20≤F.W.card) (reserve : F.W.card/(s+1)≤F.reserve.card)
  (bias : 32*(n:ℝ)*rowBias b (pStar p) n≤1)
include size ready small num side reserve bias

theorem pivot_bound (A P : Finset V) (covers : ∀v∈F.targets,v∈P) (aP : A⊆P) (disj : Disjoint P F.W)
    (u : V) (new : u∉P) (off : u∉F.W)
    (initial : 0<prob (graphLaw V p hp hq) (fun G => revealed A G=revealed A F.G))
    (pos : 0<prob (partiallyRevealed p hp hq A (revealed A F.G) initial) (F.sameRecord A P)) (d : Bit) :
    prob (condition (partiallyRevealed p hp hq A (revealed A F.G) initial) (F.sameRecord A P) pos)
      (fun G => edgeParity G (star u F.left)=d) ≤ 1/2+2*rowBias b (pStar p) n := by
  have estimate := F.query_bias false (insert u P) size hp hq ready small num side reserve
  have nonneg : 0≤F.queryError false (insert u P) p := by unfold queryError; positivity
  obtain ⟨scaled,_,cap,_⟩ := row_probabilities ready.one nonneg estimate bias
  exact (F.claim4_8 A P hp hq covers aP disj u new off (by linarith) initial pos d).trans cap

theorem fail_bound (A P : Finset V) (covers : ∀v∈F.targets,v∈P) (aP : A⊆P) (disj : Disjoint P F.W)
    (u : V) (off : u∉F.W) (alive : u∈F.left)
    (block : F.W.card/(s+1)≤(blockAt F.B F.hs F.order.length).card) (used : (F.order.length:ℝ)≤n/3)
    (initial : 0<prob (graphLaw V p hp hq) (fun G => revealed A G=revealed A F.G))
    (pos : 0<prob (partiallyRevealed p hp hq A (revealed A F.G) initial) (F.sameRecord A P)) :
    prob (condition (partiallyRevealed p hp hq A (revealed A F.G) initial) (F.sameRecord A P) pos)
      (fun G => (round G F.B F.hs F.left F.order.length u).move=.failed) ≤4*exp (-(p/64*(n:ℝ)^b)) := by
  have estimate := F.query_bias true P size hp hq ready small num side reserve
  have nonneg : 0≤F.queryError true P p := by unfold queryError; positivity
  obtain ⟨scaled,_,_,factor⟩ := row_probabilities ready.one nonneg estimate bias
  apply (F.claim4_10 A P hp hq covers aP disj u off alive (by linarith) initial pos).trans
  apply helper_loss hp hq factor
  change _≤((F.candidateBlock F.order.length).card:ℝ)
  rw [F.current_card]
  have good := ready.active_block side used
  rw [←num] at good
  exact good.trans (by exact_mod_cast Nat.sub_le_sub_right block (F.order.length/s))

end
end EvenDegeneracy.UW.Prefix
