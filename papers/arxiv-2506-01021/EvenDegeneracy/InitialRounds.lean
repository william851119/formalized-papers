import EvenDegeneracy.UWHistory
import EvenDegeneracy.Random.Failure
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace EvenDegeneracy.UW
open Finset Random CliquePowers.Entropy Real
open scoped Classical
noncomputable section
variable {V : Type*} [LinearOrder V] {s : ℕ}

/-- Removing a list of independent even-degree vertices never requests a helper. -/
theorem initial_no_helpers (G : SimpleGraph V) (blocks : Fin s → Finset V) (hs : 0<s)
    (S : Finset V) (q : ℕ) (L : List V) (indep : ∀ u∈L, ∀ v∈L, ¬G.Adj u v)
    (even : ∀ u∈L, Even (neighborCount G S u)) :
    helpers (trace G blocks hs S q L)=[] := by
  induction L generalizing S with
  | nil => rfl
  | cons u us ih =>
    have alone := (round_alone_iff G blocks hs S q u).mpr (even u (by simp))
    have keep (v) (hv : v∈us) : neighborCount G (S.erase u) v=neighborCount G S v := by
      have no := indep v (by simp [hv]) u (by simp)
      simp [neighborCount,filter_erase,erase_eq_of_notMem (show u∉S.filter (G.Adj v) by simp [no])]
    have tail := ih (S.erase u) (fun v hv w hw => indep v (by simp [hv]) w (by simp [hw]))
      (fun v hv => (keep v hv) ▸ even v (by simp [hv]))
    simpa only [trace,alone,helpers,List.filterMap_cons,helper] using tail

/-- For a feasible empty induced graph with even revealed degrees, the
bad-prefix event in the printed proof of Proposition 4.3 has probability one
if the revealed set has more than twice the proposed deviation. -/
theorem printed_prefix_fails [Fintype V] {p : ℝ} (hp : 0<p) (hq : p<1)
    (A : Finset V) (blocks : Fin s → Finset V) (hs : 0<s) (t : ℝ) (wide : 2*t<A.card) :
    ∃ live : 0<prob (graphLaw V p hp.le hq.le) (fun G => revealed A G = revealed A ⊥),
      prob (partiallyRevealed p hp.le hq.le A (revealed A ⊥) live) (fun G =>
        ((helpers (trace G blocks hs univ 0 A.toList)).length:ℝ) < (A.card:ℝ)/2-t)=1 := by
  classical
  have live := (graphLaw_positive hp hq (⊥ : SimpleGraph V)).trans_le
    (mass_le_prob _ (fun G => revealed A G=revealed A ⊥) (x:=⊥) rfl)
  let P := partiallyRevealed p hp.le hq.le A (revealed A ⊥) live
  refine ⟨live,?_⟩
  change (∑ G,if ((helpers (trace G blocks hs univ 0 A.toList)).length:ℝ) < (A.card:ℝ)/2-t
    then P.mass G else 0)=1
  rw [←P.total]
  apply sum_congr rfl
  intro G _
  by_cases reveal : revealed A G=revealed A ⊥
  · have edges := congrArg Prod.fst reveal
    have degrees := congrArg (fun z => z.2.1) reveal
    have no : ∀ u∈A.toList, ∀ v∈A.toList, ¬G.Adj u v := by
      intro u hu v hv adj
      let a : A := ⟨u,by simpa using hu⟩
      let b : A := ⟨v,by simpa using hv⟩
      change (G.induce (A : Set V)) = ((⊥ : SimpleGraph V).induce (A : Set V)) at edges
      have edge : (G.induce (A : Set V)).Adj a b := adj
      rw [edges] at edge
      exact edge
    have even : ∀ u∈A.toList, Even (neighborCount G univ u) := by
      intro u hu
      have deg := congrFun degrees (⟨u,by simpa using hu⟩ : A)
      apply ZMod.natCast_eq_zero_iff_even.mp
      simpa [revealed,neighborCount] using deg
    rw [if_pos (by rw [initial_no_helpers G blocks hs univ 0 A.toList no even]; simp; linarith)]
  · simp [P,partiallyRevealed,condition,reveal]

/-- At α=1/16, the sizes n=k^16 and |A|=k^14 obey Definition 2.1
and exceed twice the printed deviation for every k≥2. -/
theorem admissible_wide_prefix (k : ℕ) (hk : 2≤k) :
    ((k^14:ℕ):ℝ) ≤ ((k^16:ℕ):ℝ)^(1-2*(1/16:ℝ)) ∧
    2*((k^16:ℕ):ℝ)^(3/4:ℝ) < ((k^14:ℕ):ℝ) := by
  push_cast
  have power (b : ℝ) : ((k:ℝ)^16)^b=(k:ℝ)^(16*b) := by
    rw [←rpow_natCast_mul (Nat.cast_nonneg k)]
    norm_num
  rw [power,power]
  norm_num
  have two : (2:ℝ)≤k := by exact_mod_cast hk
  have pos : 0<(k:ℝ)^12 := by positivity
  have gap : 2<(k:ℝ)^2 := by nlinarith [sq_nonneg ((k:ℝ)-2)]
  nlinarith [mul_pos pos (sub_pos.mpr gap),show (k:ℝ)^14=(k:ℝ)^12*(k:ℝ)^2 by ring]

/-- Keep the initial A rounds as a deterministic error. Concentration on
the U rounds then bounds the deviation at every prefix of the full trace. -/
theorem prefix_tolerance {a u hA hU t : ℝ} (lo : 0≤hA) (hi : hA≤a)
    (estimate : |hU-u/2|≤t) : |(hA+hU)-(a+u)/2|≤t+a/2 := by
  rw [abs_le] at estimate ⊢
  constructor <;> linarith [estimate.1,estimate.2]

end
end EvenDegeneracy.UW
