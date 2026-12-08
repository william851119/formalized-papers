import BrownErdosSos.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace BrownErdosSos
open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

/-- Edges through a common t-set span at most that set together with
r−t additional vertices for every edge. -/
theorem common_set_span (B : Graph V) (p : Finset V) {r t : ℕ}
    (uniform : Uniform B r) (size : p.card=t) (common : ∀e∈B,p⊆e) :
    (vertices B).card≤(r-t)*B.card+t := by
  let extra := B.biUnion (fun e=>e\p)
  have sub : vertices B⊆p∪extra := by
    intro v h
    obtain ⟨e,inB,mem⟩ := mem_vertices.mp h
    by_cases inside : v∈p
    · exact mem_union_left _ inside
    · exact mem_union_right _ (mem_biUnion.mpr ⟨e,inB,mem_sdiff.mpr ⟨mem,inside⟩⟩)
  have total := card_biUnion_le (s:=B) (t:=fun e=>e\p)
  have eq : ∑e∈B,(e\p).card=B.card*(r-t) := by
    calc _ = ∑ _e∈B,(r-t) := sum_congr rfl fun e he=>by
               rw [card_sdiff_of_subset (common e he),size,uniform e he]
         _ = _ := by simp
  rw [eq] at total
  calc (vertices B).card ≤ (p∪extra).card := card_le_card sub
       _ ≤ p.card+extra.card := card_union_le ..
       _ ≤ _ := by rw [size,Nat.mul_comm (r-t),Nat.add_comm]; exact Nat.add_le_add_right total _

theorem link_cap (H : Graph V) {r t k : ℕ} (uniform : Uniform H r)
    (free : Free H ((r-t)*k+t) k) (p : Finset V) (size : p.card=t) :
    (H.filter (p⊆·)).card<k := by
  by_contra! large
  obtain ⟨B,sub,card⟩ := exists_subset_card_eq large
  have inH := sub.trans (filter_subset _ _)
  have bound := common_set_span B p (uniform.mono inH) size (fun e he=>(mem_filter.mp (sub he)).2)
  rw [card] at bound
  exact (free B inH card).not_ge bound

/-- A uniform polynomial bound on the finite Brown–Erdős–Sós extremum,
also valid before taking the asymptotic coefficients. -/
theorem f_le_choose (r t k n : ℕ) (tr : t≤r) :
    f r n ((r-t)*k+t) k≤n.choose t*(k-1) := by
  apply maximum_le
  intro H uniform free
  let keys := (univ : Finset (Fin n)).powersetCard t
  have exists_p (e : Finset (Fin n)) (he : e∈H) : ∃p⊆e,p.card=t :=
    exists_subset_card_eq ((uniform e he) ▸ tr)
  let pick (e : Finset (Fin n)) := if h : e∈H then (exists_p e h).choose else ∅
  have spec {e : Finset (Fin n)} (h : e∈H) : pick e⊆e ∧ (pick e).card=t := by
    simpa [pick,h] using (exists_p e h).choose_spec
  have into {e : Finset (Fin n)} (h : e∈H) : pick e∈keys :=
    mem_powersetCard.mpr ⟨subset_univ _,(spec h).2⟩
  have fiber (p : Finset (Fin n)) (hp : p∈keys) : (H.filter (pick ·=p)).card≤k-1 := by
    have hsub : H.filter (pick ·=p) ⊆ H.filter (p⊆·) := by
      intro e he
      obtain ⟨h,eq⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨h,eq ▸ (spec h).1⟩
    have cap := link_cap H uniform free p (mem_powersetCard.mp hp).2
    apply (card_le_card hsub).trans
    have smaller := Nat.le_pred_of_lt cap
    rw [Nat.pred_eq_sub_one] at smaller
    convert smaller using 1 <;> first | rfl | congr!
  have bound := sum_le_sum fiber
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun e h=>into h)] at bound
  simpa [keys] using bound

end
end BrownErdosSos
