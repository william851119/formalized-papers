import VertexMinor.BipartiteAsymptotic
import VertexMinor.BipartiteTransfer
import VertexMinor.PlacementFair
import VertexMinor.FixedRectangle

namespace VertexMinor.Bipartite
open Finset Matrix Filter Real EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical Topology
noncomputable section

/-- The quantitative unnumbered conclusion on p. 10, allowing any prescribed ordering
of both target classes, independently of the initial side of each label. -/
theorem ordered_finite {a b k : ℕ} {p : ℝ} (hp : 0≤p) (hq : p≤1) (bal : b≤a)
    (large : 4096≤(pStar p)^2*b) (small : (k:ℝ)≤pStar p*sqrt b/262144)
    (budget : k*log a≤(pStar p)^2*b/262144) :
    1-6*exp (-((pStar p)^2*b)/65536) ≤ success a b k p hp hq := by
  let q := pStar p
  have hn : 0≤q := le_min hp (by linarith)
  have hh : q≤1/2 := by change min p (1-p)≤1/2; by_cases h:p≤1/2; exact (min_le_left ..).trans h; exact (min_le_right ..).trans (by linarith)
  let m := blockSize b q
  let t := pivotSize b
  have h := sizes bal hn hh large small budget
  let F := (2:ℝ)^(2*k^2)*(7/8:ℝ)^m+2*(m:ℝ)^k/(2:ℝ)^m
  let D := (2:ℝ)^(-(q^2*t/6))+2*(1-q)^t
  have nn : 0≤F+D := by
    have : 0≤1-q := by linarith
    dsimp [F,D]; positivity
  have fixed {u v l r : ℕ} (size : u+v+l+r=k) (i : Fin v⊕Fin l ↪ Fin a) (j : Fin u⊕Fin r ↪ Fin b)
      (Y : Matrix (Fin u⊕Fin l) (Fin v⊕Fin r) Bit) :
      prob (iidBits p hp hq (Fin a×Fin b)) (fun A=>¬(ofMatrix (Function.curry A)).MinorOn (labels i j) (ofMatrix Y))≤F+D := by
    have fit : k+2*m+2*t≤b := h.fit
    apply fixed_of_local (m:=m) (d:=m) (t:=t) i j (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega) Y hp hq F D
      (fair_placement_failure h.two size Y)
    intro Bad
    have dim : ((Fintype.card (PreL v l m m):ℝ)+Fintype.card (PreR u r m m))≤q^2*t/6 := by
      simp only [PreL,PreR,Fintype.card_sum,Fintype.card_fin,Nat.cast_add]
      have hm : (k:ℝ)+4*m≤q^2*t/6 := h.mix
      have eq : (u:ℝ)+v+l+r=k := by exact_mod_cast size
      linarith
    have bound := fixed_rectangle_transfer (U:=PreL v l m m) (V:=PreR u r m m) (t:=t) h.pos hp hq dim Bad
    convert bound using 1
    · congr!
    · dsimp only [D,q]; ring
  have cap := probability_of_fixed (I:=Fin a) (J:=Fin b) (k:=k) (iidBits p hp hq (Fin a×Fin b)) nn fixed
  have total := h.total
  simp only [Fintype.card_fin] at cap
  have fail := cap.trans (show _≤6*exp (-(q^2*b)/65536) by
    convert total using 1
    dsimp only [F,D,m,t]
    ring)
  rw [prob_compl] at fail
  change _ ≤ prob _ _
  linarith

/-- High probability throughout the final range in Section 4, with an explicit absolute constant. -/
theorem ordered_universality (a b k : ℕ→ℕ) (p : ℕ→ℝ) (hp : ∀n,0≤p n) (hq : ∀n,p n≤1)
    (grow : Tendsto a atTop atTop) (balanced : ∀ᶠ n : ℕ in atTop,b n≤a n)
    (small : ∀ᶠ n : ℕ in atTop, (k n:ℝ)≤min (pStar (p n)*sqrt (b n))
      ((pStar (p n))^2*b n/log (a n))/262144) :
    Tendsto (fun n=>success (a n) (b n) (k n) (p n) (hp n) (hq n)) atTop (𝓝 1) :=
  whp_of_bound a b k p hp hq grow balanced small (fun n=>ordered_finite (hp n) (hq n))

end
end VertexMinor.Bipartite
