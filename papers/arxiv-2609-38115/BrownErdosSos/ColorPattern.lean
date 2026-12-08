import BrownErdosSos.IsolatedFactor
import BrownErdosSos.PackingOverlap

namespace BrownErdosSos.Packing
open Finset EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def matchesPattern (T : Finset I) (want x : I→Bit) := ∀i∈T,x i=want i

def indicator (event : Prop) : ℝ := if event then 1 else 0

omit [Fintype I] [DecidableEq I] in
theorem read_pattern (T : Finset I) (want : I→Bit) :
    DependsOn T (fun x=>indicator (matchesPattern T want x)) := by
  intro x y eq
  have same : matchesPattern T want x ↔ matchesPattern T want y :=
    ⟨fun h i hi=>(eq i hi).symm.trans (h i hi),fun h i hi=>(eq i hi).trans (h i hi)⟩
  simp only [indicator,same]

/-- Probability of specifying the colors of a finite set of independent
coordinates. This also covers the empty specification. -/
theorem mean_pattern (p : ℝ) (hp : 0≤p) (hq : p≤1) (T : Finset I) (want : I→Bit) :
    mean (iidBits p hp hq I) (fun x=>indicator (matchesPattern T want x)) =
      ∏i∈T,bitMass p (want i) := by
  classical
  let weight (i : I) (v : Bit) := bitMass p v*(if i∈T → v=want i then 1 else 0)
  have factor (x : I→Bit) :
      (iidBits p hp hq I).mass x*indicator (matchesPattern T want x) = ∏i,weight i (x i) := by
    rw [show (∏i,weight i (x i))=(∏i,bitMass p (x i))*(∏i,if i∈T→x i=want i then (1:ℝ) else 0)
      from prod_mul_distrib]
    congr 1
    by_cases ok : matchesPattern T want x
    · have yes (i : I) : i∈T→x i=want i := ok i
      rw [indicator,if_pos ok]
      exact (prod_eq_one (fun i _=>if_pos (yes i))).symm
    · have witness : ∃ i∈T,x i≠want i := by simpa [matchesPattern] using ok
      obtain ⟨i,mem,no⟩ := witness
      rw [prod_eq_zero (mem_univ i) (by simp [mem,no])]
      simp [indicator,ok]
  have one (i : I) : ∑v,weight i v=if i∈T then bitMass p (want i) else 1 := by
    by_cases hi : i∈T
    · simp [weight,hi,mul_ite]
    · simp [weight,hi,bitMass_sum]
  simp only [mean,factor,←Fintype.prod_sum weight,one,prod_ite_mem,univ_inter]

variable {V W : Type*} [Fintype V] [Fintype W] {r t : ℕ}

/-- The color at the root is fixed to blue. The indicator is therefore
determined entirely by the other t-sets of the copy. -/
def rootResource (f : V↪W) (root : Finset W) (t : ℕ) : Graph W :=
  ((supportOf f).powersetCard t).erase root

omit [Fintype W] in
theorem mem_rootResource (f : V↪W) (root z : Finset W) :
    z∈rootResource f root t ↔ z≠root ∧ z⊆supportOf f ∧ z.card=t := by
  simp only [rootResource,mem_erase,mem_powersetCard]

def wantColor (S : Seed V r t) (f : V↪W) (z : Finset W) : Bit :=
  if z∈relabel f S.J then 1 else 0

def colorFamily (t : ℕ) (x : Finset W→Bit) : Graph W :=
  (univ.powersetCard t).filter (fun z=>x z=1)

def rootedIndicator (S : Seed V r t) (root : Finset W) (f : V↪W) (x : Finset W→Bit) :=
  indicator (matchesPattern (rootResource f root t) (wantColor S f) x)

theorem root_matches (S : Seed V r t) {root : Finset W} {f : V↪W} (rooted : root∈relabel f S.J)
    (x : Finset W→Bit) (blue : x root=1) :
    matchesPattern (rootResource f root t) (wantColor S f) x ↔ Admissible S (colorFamily t x) f := by
  constructor
  · intro pat z sub size
    have law : x z=wantColor S f z := by
      by_cases eq : z=root
      · subst z; simp [blue,wantColor,rooted]
      · exact pat z (mem_erase.mpr ⟨eq,mem_powersetCard.mpr ⟨sub,size⟩⟩)
    by_cases reserved : z∈relabel f S.J <;> simp_all [colorFamily,mem_powersetCard,wantColor]
  · intro h z mem
    have inside := mem_powersetCard.mp (mem_erase.mp mem).2
    have same := h z inside.1 inside.2
    simp [colorFamily,mem_powersetCard,inside.2] at same
    rcases bit_cases (x z) with hz|hz <;> simp_all [wantColor]

end
end BrownErdosSos.Packing
