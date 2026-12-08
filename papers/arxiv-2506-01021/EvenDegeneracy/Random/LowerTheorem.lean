import EvenDegeneracy.Random.Obstruction
import EvenDegeneracy.Random.LowerProbability
import EvenDegeneracy.Random.UnbalancedTheorem

namespace EvenDegeneracy.Random.Obstruction
open Finset SimpleGraph Real Filter CliquePowers.Entropy
open scoped Classical Topology
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def exceptional (C : Finset V) (a : V) := insert a (univ\C)
def reserved (C : Finset V) (a : V) := between (exceptional C a) univ

theorem complete_preserves (C : Finset V) (a : V) (G : SimpleGraph V) (e : Pair V) (outside : e∉reserved C a) :
    encode (complete C a G) e=encode G e := by
  obtain ⟨x,y,eq⟩ : ∃x y,e.val=s(x,y) := Sym2.inductionOn e.val (fun x y=>⟨x,y,rfl⟩)
  have miss (v w : V) (same : e.val=s(v,w)) : v∉exceptional C a :=
    fun h=>outside ((mem_between ..).mpr ⟨v,h,w,mem_univ _,same⟩)
  have mx := miss x y eq
  have my := miss y x (eq.trans Sym2.eq_swap)
  simp only [exceptional,mem_insert,not_or] at mx my
  have cx : x∈C := by by_contra h; exact mx.2 (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  have cy : y∈C := by by_contra h; exact my.2 (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  simp [encode,eq,complete,mx.1,cx,my.1,cy]

private theorem reserved_card (C : Finset V) (a : V) (few : (univ\C).card≤1) :
    (reserved C a).card ≤ 2*Fintype.card V := by
  have s : (exceptional C a).card≤2 := (card_insert_le ..).trans (by omega)
  calc
    _ ≤ ∑x∈exceptional C a,(star x univ).card := card_biUnion_le
    _ ≤ ∑_x∈exceptional C a,Fintype.card V := sum_le_sum (fun x _=>by rw [star_card]; exact (card_erase_le ..).trans_eq card_univ)
    _ ≤ _ := by rw [sum_const]; exact Nat.mul_le_mul_right (Fintype.card V) s

theorem core_failure_probability {p : ℝ} (hp : 0≤p) (hq : p≤1) (C : Finset V) (a : V)
    (ha : a∈C) (large : 2<C.card) (even : Even C.card) (few : (univ\C).card≤1) :
    (pStar p)^(2*Fintype.card V) ≤ prob (graphLaw V p hp hq) (fun G=>¬EvenDegenerate G) := by
  let T := reserved C a
  have star : 0≤pStar p := le_min hp (sub_nonneg.mpr hq)
  have one : pStar p≤1 := (min_le_left ..).trans hq
  rw [graphLaw,prob_after_push]
  refine (pow_le_pow_of_le_one star one (reserved_card C a few)).trans (lower_of_completions hp hq T _ ?_)
  intro v
  let base := merge T (fun _=>0) v
  let G := edgeCoordinates V base
  let H := complete C a G
  use inside T (encode H)
  have eq : merge T (inside T (encode H)) v = encode H := by
    funext e
    by_cases mem : e∈T
    · simp [merge,mem,inside]
    · rw [merge_outside _ _ _ _ mem]
      rw [show encode H e=encode G e from complete_preserves C a G e mem]
      have id := congrFun ((edgeCoordinates V).left_inv base) e
      change encode G e=base e at id
      rw [id]
      exact (merge_outside ..).symm
  rw [eq,show edgeCoordinates V (encode H)=H from (edgeCoordinates V).right_inv H]
  exact complete_obstruction C a ha G large even

/-- The exponential lower bound mentioned after Theorem 1.3, with explicit finite constants
for both parities of the ground-set size. -/
theorem lower_failure {p : ℝ} (hp : 0<p) (hq : p<1) (n : ℕ) (hn : 5≤n) :
    (pStar p)^(2*n)≤prob (graphLaw (Fin n) p hp.le hq.le) (fun G=>¬EvenDegenerate G) := by
  haveI : NeZero n := ⟨by omega⟩
  let C : Finset (Fin n) := if Even n then univ else univ.erase 0
  have card : C.card=if Even n then n else n-1 := by by_cases par:Even n <;> simp [C,par]
  have large : 2<C.card := by rw [card]; split <;> omega
  have even : Even C.card := by rw [card]; split <;> rename_i par; exact par; rw [Nat.even_iff] at par ⊢; omega
  have few : (univ\C).card≤1 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card]
    split <;> omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<C.card by omega)
  simpa only [Fintype.card_fin] using core_failure_probability hp.le hq.le C a ha large even few

theorem exponential_lower {p : ℝ} (hp : 0<p) (hq : p<1) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, exp (-c*n)≤prob (graphLaw (Fin n) p hp.le hq.le) (fun G=>¬EvenDegenerate G) := by
  have sp := Bipartite.pStar_pos hp hq
  have sm : pStar p<1 := (Bipartite.pStar_half p).trans_lt (by norm_num)
  refine ⟨-2*log (pStar p),by nlinarith [log_neg sp sm],?_⟩
  filter_upwards [eventually_ge_atTop (5:ℕ)] with n hn
  refine le_trans (le_of_eq ?_) (lower_failure hp hq n hn)
  rw [←exp_log sp,←exp_nat_mul]
  congr 1
  push_cast; rw [log_exp]; ring

end
end EvenDegeneracy.Random.Obstruction
