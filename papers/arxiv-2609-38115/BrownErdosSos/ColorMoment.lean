import BrownErdosSos.ColorExpectation
import BrownErdosSos.RootCount

namespace BrownErdosSos.Packing
open Finset EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {r t n : ℕ}

def expectedDegree (S : Seed V r t) (n : ℕ) (p : ℝ) : ℝ :=
  ((S.J.card*(t.factorial*(n-t).descFactorial (Fintype.card V-t)) : ℕ) : ℝ) *
    patternProbability S p

/-- Count rooted copies with the required colors on every t-set except the root. -/
def countAtRoot (S : Seed V r t) (x : Finset (Fin n)) (c : Finset (Fin n)→Bit) : ℝ :=
  ∑f : roots S x,rootedIndicator S x f.val c

theorem countAtRoot_blue (S : Seed V r t) (x : Finset (Fin n)) (c : Finset (Fin n)→Bit)
    (blue : c x=1) :
    countAtRoot S x c=((roots S x).filter (Admissible S (colorFamily t c))).card := by
  classical
  rw [countAtRoot,natCast_card_filter]
  have term (f : roots S x) :
      rootedIndicator S x f.val c=if Admissible S (colorFamily t c) f.val then 1 else 0 := by
    simp only [rootedIndicator,indicator,root_matches S (mem_filter.mp f.prop).2 c blue]
  simp only [term]
  exact sum_coe_sort (roots S x) (fun f=>if Admissible S (colorFamily t c) f then (1:ℝ) else 0)

theorem rooted_moment_bound (S : Seed V r t) (x : Finset (Fin n)) (size : x.card=t)
    (p : ℝ) (hp : 0≤p) (hq : p≤1) (h : ℕ) :
    mean (iidBits p hp hq (Finset (Fin n))) (fun c=>(countAtRoot S x c-expectedDegree S n p)^(2*h)) ≤
      (surviving S x h).card := by
  let X (f : roots S x) (c : Finset (Fin n)→Bit) := rootedIndicator S x f.val c-patternProbability S p
  let D (f : roots S x) := rootResource f.val x t
  have readX (f : roots S x) : DependsOn (D f) (X f) := by
    intro c d same
    exact congrArg (fun v=>v-patternProbability S p) (read_pattern (D f) (wantColor S f.val) c d same)
  have center (f : roots S x) : mean (iidBits p hp hq _) (X f)=0 := by
    dsimp only [X]
    rw [←rooted_mean S x f.val (mem_filter.mp f.prop).2 p hp hq]
    exact mean_center _ _
  have bounded (f : roots S x) (c) : |X f c|≤1 := by
    obtain ⟨lo,hi⟩ := patternProbability_mem S hp hq
    dsimp only [X,rootedIndicator,indicator]
    split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith
  have isolated (f : Fin (2*h) → roots S x) (out : f∉surviving S x h) :
      ∃j,∀i,i≠j→Disjoint (D (f j)) (D (f i)) := by
    simpa [surviving,D] using out
  have total (c : Finset (Fin n)→Bit) :
      (∑f,X f c)=countAtRoot S x c-expectedDegree S n p := by
    simp only [X,sum_sub_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,
      countAtRoot,expectedDegree,roots_card S x size]
  simpa only [total] using dependent_moment p hp hq D X readX center bounded (2*h)
    (surviving S x h) isolated

/-- Markov's inequality after removing all tuples with an isolated centered copy. -/
theorem rooted_tail_bound (S : Seed V r t) (x : Finset (Fin n)) (size : x.card=t)
    (p : ℝ) (hp : 0≤p) (hq : p≤1) (h k : ℕ) (keq : k=2*h*(Fintype.card V-t)-h)
    (fits : k≤n) (L : ℝ) (pos : 0<L) :
    prob (iidBits p hp hq _) (fun c=>L≤|countAtRoot S x c-expectedDegree S n p|)*L^(2*h)≤
      ((n^k*(t+k)^(Fintype.card V*(2*h)) : ℕ) : ℝ) := by
  apply (moment_tail _ _ h L pos).trans
  apply (rooted_moment_bound S x size p hp hq h).trans
  exact_mod_cast surviving_count S x size h k keq fits

end
end BrownErdosSos.Packing
