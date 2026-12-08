import NearlyEven.InstanceScan
import EvenDegeneracy.Random.Events

namespace NearlyEven.Scan
open Finset EvenDegeneracy.Random CliquePowers.Entropy Filter Real
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {p : ℝ} {n : ℕ}

def badScan (J : Instance V p n) [LinearOrder V] (D A : Finset V) (ω : Coord V→Bit) :=
  ∃U∈J.F, remaining ((U∪D)∪A) (labelAfter (J.graph ω) (J.labels ω U))∉family A ⌈sqrt (A.card:ℝ)⌉₊

/-- The probability of a bad scan for at least one prescribed starting set. -/
theorem family_scan {p : ℝ} (hp : 0<p) (hp' : p<1) :
    ∀ᶠ s : ℕ in atTop, ∀{V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
      (J : Instance V p n) [LinearOrder V] (D A : Finset V),
      A.card=s → A⊆J.B → D⊆J.B → (∀x∈J.X∪D,∀y∈A,x<y) →
      prob J.law (badScan J D A) ≤
        exp ((n:ℝ)^(3/4:ℝ))*((n:ℝ)^2+n)^2*(1-min p (1-p))^((s:ℝ)/2) := by
  filter_upwards [instance_scan hp hp'] with s scan
  intro V inst d n J ord D A size ab db before
  obtain rfl : d=ord.toDecidableEq := Subsingleton.elim ..
  let E (U : ↥J.F) (ω : Coord V→Bit) := remaining ((U.val∪D)∪A)
    (labelAfter (J.graph ω) (J.labels ω U.val))∉family A ⌈sqrt (s:ℝ)⌉₊
  let c := (1-min p (1-p))^((s:ℝ)/2)
  have cp : 0≤c := rpow_nonneg (by linarith [min_le_left p (1-p)]) _
  have each (U : ↥J.F) : prob J.law (E U) ≤ ((n:ℝ)^2+n)^2*c := by
    have ux := J.subsets U.val U.property
    have off : Disjoint (J.X\U.val) ((U.val∪D)∪A) := by
      apply disjoint_left.mpr
      intro x hx m
      obtain ⟨hx,hu⟩ := mem_sdiff.mp hx
      have out := disjoint_left.mp J.disjoint hx
      rcases mem_union.mp m with w|a
      · exact (mem_union.mp w).elim hu (fun h=>out (db h))
      · exact out (ab a)
    have bound := scan J (U.val∪D) A U.val size ab ux off
      (fun x hx=>before x ((mem_union.mp hx).elim (fun h=>mem_union_left _ (ux h)) (mem_union_right _)))
    have card := ((U.val∪D)∪A).card_le_univ.trans J.card_vertices
    have realCard : (((U.val∪D)∪A).card:ℝ)≤(n:ℝ)^2+n := by exact_mod_cast card
    exact bound.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) realCard 2) cp)
  calc
    _ ≤ prob J.law (fun ω=>∃U,E U ω) := by
      apply prob_mono
      rintro ω ⟨U,m,h⟩
      exact ⟨⟨U,m⟩,by simpa [E,←size] using h⟩
    _ ≤ _ := prob_union_le J.law E
    _ ≤ ∑ _U : ↥J.F, ((n:ℝ)^2+n)^2*c := sum_le_sum (fun U _=>each U)
    _ = (J.F.card:ℝ)*(((n:ℝ)^2+n)^2*c) := by simp
    _ ≤ exp ((n:ℝ)^(3/4:ℝ))*(((n:ℝ)^2+n)^2*c) :=
      mul_le_mul_of_nonneg_right J.family_bound (mul_nonneg (sq_nonneg _) cp)
    _ = _ := by ring

end
end NearlyEven.Scan
