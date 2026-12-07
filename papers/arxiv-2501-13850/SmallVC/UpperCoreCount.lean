import SmallVC.UpperCores
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Bounds

namespace SmallVC
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [DecidableEq α]

/-- For a fixed core, pairs of distinct repeated edges give distinct
missing d-sets. The missing d-set identifies both edges by its two
vertices off the core. -/
theorem core_pairs_bound {F L : Finset (Finset α)} {w : Finset α → Finset α}
    {V J C : Finset α} {d : ℕ} (wit : ∀ A∈F, Missing F A (w A))
    (data : ∀ D∈L, Nonempty (CorePair F w J D C d)) (inV : ∀ D∈L, D ⊆ V) :
    L.card.choose 2 ≤ (((V.powersetCard d \ outsideEdges F J).filter (C ⊆ ·))).card := by
  classical
  let M := (V.powersetCard d \ outsideEdges F J).filter (C ⊆ ·)
  let hits (Q : Finset α) := L.filter (fun A => ∃ x∈A\C, x∈Q)
  have maps : L.powersetCard 2 ⊆ M.image hits := by
    intro S hS
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hS
    obtain ⟨D,E,ne,rfl⟩ := card_eq_two.mp sz
    have dl := sub (mem_insert_self ..)
    have el := sub (mem_insert_of_mem (mem_singleton_self E))
    obtain ⟨a⟩ := data D dl
    obtain ⟨b⟩ := data E el
    obtain ⟨p,hp,q,hq,missing⟩ := a.cross_missing b wit ne
    let Q := insert p (insert q C)
    have pC := (mem_sdiff.mp hp).2
    have qC := (mem_sdiff.mp hq).2
    have pq : p≠q := fun eq => disjoint_left.mp (a.petals_disjoint b wit ne) hp (eq ▸ hq)
    have v : Q ⊆ V := insert_subset (inV D dl (mem_sdiff.mp hp).1)
      (insert_subset (inV E el (mem_sdiff.mp hq).1) (a.sub.trans (inV D dl)))
    have qs : Q.card=d := by
      rw [show Q=insert p (insert q C) from rfl,card_insert_of_notMem (by simpa [pq] using pC),card_insert_of_notMem qC]
      have := a.size
      omega
    refine mem_image.mpr ⟨Q,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨v,qs⟩,missing⟩,
      (subset_insert ..).trans (subset_insert ..)⟩,?_⟩
    ext T
    constructor
    · intro m
      obtain ⟨tl,x,hx,here⟩ := mem_filter.mp m
      obtain ⟨t⟩ := data T tl
      rcases mem_insert.mp here with rfl|here
      · exact mem_insert.mpr (Or.inl (by
          by_contra no
          exact disjoint_left.mp (t.petals_disjoint a wit no) hx hp))
      rcases mem_insert.mp here with rfl|old
      · exact mem_insert_of_mem (mem_singleton.mpr (by
          by_contra no
          exact disjoint_left.mp (t.petals_disjoint b wit no) hx hq))
      · exact ((mem_sdiff.mp hx).2 old).elim
    · intro h
      rcases mem_insert.mp h with rfl|one
      · exact mem_filter.mpr ⟨dl,p,hp,mem_insert_self ..⟩
      · obtain rfl := mem_singleton.mp one
        exact mem_filter.mpr ⟨el,q,hq,mem_insert_of_mem (mem_insert_self ..)⟩
  have count := (card_le_card maps).trans card_image_le
  simpa only [card_powersetCard] using count

/-- Sum the pair counts over all (d−2)-cores; each missing d-set can
contain at most 2^d distinct cores. -/
theorem core_sum_choose {V : Finset α} {E : Finset (Finset α)} {d : ℕ}
    (value : Finset α → ℕ) (pair : ∀ C∈V.powersetCard (d-2),
      (value C).choose 2 ≤ (((V.powersetCard d \ E).filter (C ⊆ ·))).card) :
    ∑ C∈V.powersetCard (d-2), (value C).choose 2 ≤ (V.powersetCard d \ E).card*2^d := by
  let cores := V.powersetCard (d-2)
  let M := V.powersetCard d \ E
  calc
    _ ≤ ∑ C∈cores, (M.filter (C ⊆ ·)).card := sum_le_sum pair
    _ = ∑ A∈M, (cores.filter (· ⊆ A)).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow ..
    _ ≤ ∑ _A∈M, 2^d := by
      apply sum_le_sum
      intro A ha
      have sub : cores.filter (· ⊆ A) ⊆ A.powerset := fun B hx => mem_powerset.mpr (mem_filter.mp hx).2
      simpa only [card_powerset,(mem_powersetCard.mp (mem_sdiff.mp ha).1).2] using card_le_card sub
    _ = _ := by simp [M]

private theorem square_choose_two (m : ℕ) : m^2 ≤ 4*m.choose 2+1 := by
  have eq : m.choose 2 * 2=m*(m-1) := by simpa using Nat.choose_succ_right_eq m 1
  cases m with
  | zero => decide
  | succ k =>
    simp only [Nat.succ_sub_one] at eq
    nlinarith [sq_nonneg (k:ℤ)]

/-- Cauchy–Schwarz in Claim 3.8 applied to the number of repeated edges
per core. The resulting error is sqrt(K n^(d−1)) + n^(d−2). -/
theorem sum_core_sizes {ι : Type*} {s : Finset ι} {n d : ℕ} {K : ℝ}
    (value : ι → ℕ) (hd : 2≤d) (k0 : 0≤K) (count : s.card ≤ n^(d-2))
    (pairs : ((∑ C∈s, (value C).choose 2 : ℕ):ℝ) ≤ (2:ℝ)^d*(K*n)) :
    ((∑ C∈s, value C : ℕ):ℝ) ≤ (2^(d+1):ℝ)*Real.sqrt (K*(n:ℝ)^(d-1))+(n:ℝ)^(d-2) := by
  have sqs : ∑ C∈s, (value C)^2 ≤ 4*(∑ C∈s,(value C).choose 2)+s.card := by
    calc _ ≤ ∑ C∈s, (4*(value C).choose 2+1) := sum_le_sum fun C _ => square_choose_two _
         _ = _ := by rw [sum_add_distrib,mul_sum]; simp
  have cs : (∑ C∈s, value C)^2 ≤ s.card*∑ C∈s, (value C)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => 1) value
  have natBound := cs.trans (Nat.mul_le_mul count sqs)
  have bound := (Nat.cast_le (α:=ℝ)).mpr natBound
  push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at bound
  have fact : (n:ℝ)^(d-2) * (n:ℝ) = n^(d-1) := by
    rw [←pow_succ,show d-2+1=d-1 by omega]
  have t : (0:ℝ)≤K*n^(d-1) := by positivity
  have sq := Real.sq_sqrt t
  have c : (s.card:ℝ)≤(n:ℝ)^(d-2) := by exact_mod_cast count
  have lift := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left pairs
    (show (0:ℝ)≤4 by norm_num)) c) (show 0≤(n:ℝ)^(d-2) by positivity)
  have major : (n:ℝ)^(d-2)*(4*(2^d*(K*n))+(n:ℝ)^(d-2)) =
      4*(2:ℝ)^d*(K*n^(d-1))+((n:ℝ)^(d-2))^2 := by
    rw [←fact]; ring
  have power : (1:ℝ)≤2^d := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have coeff : 4*(2:ℝ)^d ≤ (2^(d+1):ℝ)^2 := by rw [pow_succ (2:ℝ) d]; nlinarith [mul_nonneg (sub_nonneg.mpr power) (show (0:ℝ)≤2^d by positivity)]
  have scale := mul_le_mul_of_nonneg_right coeff t
  have cap := bound.trans (lift.trans_eq major)
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [cap,scale,sq,mul_nonneg (show 0 ≤ (2^(d+1):ℝ)*Real.sqrt (K*(n:ℝ)^(d-1)) by positivity) (show 0 ≤ (n:ℝ)^(d-2) by positivity),
    congrArg (fun z : ℝ => (2^(d+1):ℝ)^2*z) sq]

end
end SmallVC
