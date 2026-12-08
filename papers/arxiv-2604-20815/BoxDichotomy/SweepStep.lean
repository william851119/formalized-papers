import BoxDichotomy.SweepRebuild

namespace BoxDichotomy.Sweep
open Finset
open scoped Classical
noncomputable section
variable {n t k T : ℕ} {A : ℕ→Finset (Fin n)} {site : ℕ→Fin n}

def regular (A : ℕ→Finset (Fin n)) (t : ℕ) (b : Tile) := 2*t≤load (A b.born) b.lo b.hi

def debt (site : ℕ→Fin n) (k : ℕ) (b : Tile) := spent site (b.area n) b.born k

structure Snapshot (A : ℕ→Finset (Fin n)) (site : ℕ→Fin n) (t k : ℕ) where
  nodes : Finset Tile
  partition : Partition n nodes
  born : ∀b∈nodes,b.born≤k
  short : ∀b∈nodes,debt site k b<t
  size : ∀b∈nodes,load (A b.born) b.lo b.hi≤4*t
  alone : ∀b∈nodes,¬regular A t b → nodes={b}

def Snapshot.potential (S : Snapshot A site t k) := ∑ b∈S.nodes,debt site k b

structure Advance (S : Snapshot A site t k) where
  next : Snapshot A site t (k+1)
  new : Finset Tile
  tracked : ∀ b∈next.nodes,regular A t b → b∈S.nodes ∨ b∈new
  all_reg : ∀ b∈new,regular A t b
  charge : new.card*t + 2*next.potential ≤ 2*S.potential+2

private theorem spent_at (S : Snapshot A site t k) {b} (hb : b∈S.nodes) (here : site k∈b.area n)
    {c} (hc : c∈S.nodes) : debt site (k+1) c=debt site k c + if c=b then 1 else 0 := by
  rw [debt,spent_succ _ _ (S.born c hc)]
  by_cases eq : c=b
  · subst c; simp [debt,here]
  · have no : site k∉c.area n := fun h=>disjoint_left.mp (S.partition.disj c hc b hb eq) h here
    simp [debt,no,eq]

private theorem total_after (S : Snapshot A site t k) {b} (hb : b∈S.nodes) (here : site k∈b.area n) :
    ∑c∈S.nodes,debt site (k+1) c = S.potential+1 := by
  calc _ = ∑c∈S.nodes,(debt site k c + if c=b then 1 else 0) := sum_congr rfl (fun _ h=>spent_at S hb here h)
       _ = _ := by simp [sum_add_distrib,Snapshot.potential,hb]

theorem advance (S : Snapshot A site t k) (ht : 0<t) (endTime : k<T)
    (change : ∀i<T,∀v,v≠site i → (v∈A (i+1) ↔ v∈A i)) : Nonempty (Advance S) := by
  obtain ⟨b,hb,here⟩ := S.partition.covers (site k)
  have allDebt (c) (hc : c∈S.nodes) : debt site (k+1) c≤t := by
    rw [spent_at S hb here hc]
    have := S.short c hc
    split <;> omega
  by_cases rebuild : t≤debt site (k+1) b
  · have cap (c) (hc : c∈S.nodes) := load_control site (s:=c.born) (k:=k+1) (by have := S.born c hc; omega)
      (by omega : k+1≤T) change (c.area n)
    have max (c) (hc : c∈S.nodes) : load (A (k+1)) c.lo c.hi≤5*t := by
      have upper := (cap c hc).1
      change load (A (k+1)) c.lo c.hi ≤ load (A c.born) c.lo c.hi+debt site (k+1) c at upper
      have := S.size c hc
      have := allDebt c hc
      omega
    have min (more : S.nodes≠{b}) (c) (hc : c∈S.nodes) : t≤load (A (k+1)) c.lo c.hi := by
      have reg : regular A t c := by
        by_contra no
        have single := S.alone c hc no
        have eq : b=c := mem_singleton.mp (single ▸ hb)
        exact more (eq ▸ single)
      have lower := (cap c hc).2
      change load (A c.born) c.lo c.hi ≤ load (A (k+1)) c.lo c.hi+debt site (k+1) c at lower
      unfold regular at reg
      have := allDebt c hc
      omega
    let old := (choose_retire S.partition hb max min).some
    let new := (choose_new (k+1) old.lo old.hi ht old.valid old.size).some
    let U := (S.nodes\old.old)∪new.fresh
    have keep {c} (hc : c∈S.nodes\old.old) : c≠b := fun eq=>(mem_sdiff.mp hc).2 (eq ▸ old.includes)
    have bornNew {c} (hc : c∈new.fresh) : c.born=k+1 := new.born _ hc
    have nilDebt {c} (hc : c∈new.fresh) : debt site (k+1) c=0 := by
      simp only [debt,bornNew hc,spent_self]
    let next : Snapshot A site t (k+1) := {
      nodes := U
      partition := S.partition.replace old.prior old.range new.range new.fit new.apart
      born := by
        intro c hc
        rcases mem_union.mp hc with hc|hc
        · exact (S.born _ (mem_sdiff.mp hc).1).trans (Nat.le_succ _)
        · exact (bornNew hc).le
      short := by
        intro c hc
        rcases mem_union.mp hc with h|h
        · simpa only [spent_at S hb here (mem_sdiff.mp h).1,if_neg (keep h),add_zero] using S.short c (mem_sdiff.mp h).1
        · simpa only [nilDebt h] using ht
      size := by
        intro c hc
        rcases mem_union.mp hc with h|h
        · exact S.size c (mem_sdiff.mp h).1
        · rw [bornNew h]
          exact new.size c h
      alone := by
        intro c hc no
        rcases mem_union.mp hc with h|h
        · have eq := S.alone c (mem_sdiff.mp h).1 no
          exact False.elim (keep h ((mem_singleton.mp (eq ▸ hb)).symm))
        · have small := new.small c h (by simpa only [regular,bornNew h,not_le] using no)
          simp [U,old.small small.2,small.1] }
    let added := new.fresh.filter (regular A t)
    refine ⟨⟨next,added,?_,fun c h=>(mem_filter.mp h).2,?_⟩⟩
    · intro c hc reg
      rcases mem_union.mp hc with h|h
      · exact Or.inl (mem_sdiff.mp h).1
      · exact Or.inr (mem_filter.mpr ⟨h,reg⟩)
    · have freshZero : ∑ c∈new.fresh,debt site (k+1) c=0 := sum_eq_zero (fun _ h=>nilDebt h)
      have union : next.potential≤∑ c∈S.nodes\old.old,debt site (k+1) c := by
        have sep : Disjoint (S.nodes\old.old) new.fresh := disjoint_left.mpr (by
          intro c h o
          have := S.born _ (mem_sdiff.mp h).1
          have := bornNew o
          omega)
        change ∑ c∈(S.nodes\old.old)∪new.fresh,debt site (k+1) c ≤ _
        rw [sum_union sep,freshZero,add_zero]
      have loss := sum_sdiff (f:=debt site (k+1)) old.prior
      have spentEnough : t≤∑ c∈old.old,debt site (k+1) c :=
        rebuild.trans (single_le_sum (fun c _=>Nat.zero_le (debt site (k+1) c)) old.includes)
      rw [total_after S hb here] at loss
      have count := (card_filter_le new.fresh (regular A t)).trans new.card_le
      have bornCost : added.card*t≤2*t := Nat.mul_le_mul_right t count
      omega
  · let next : Snapshot A site t (k+1) := {
      nodes := S.nodes, partition := S.partition, size := S.size, alone := S.alone
      born := fun c hc=>(S.born c hc).trans (Nat.le_succ _)
      short := by
        intro c hc
        by_cases eq : c=b
        · exact eq ▸ Nat.lt_of_not_ge rebuild
        · simpa only [spent_at S hb here hc,if_neg eq,add_zero] using S.short c hc }
    refine ⟨⟨next,∅,fun _ hc _=>Or.inl hc,by simp,?_⟩⟩
    change (∅:Finset Tile).card*t+2*(∑ c∈S.nodes,debt site (k+1) c)≤_
    rw [total_after S hb here]
    simp [Nat.mul_add]

end
end BoxDichotomy.Sweep
