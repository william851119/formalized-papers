import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

namespace EvenDegeneracy.OrderedBlocks
open Finset
open scoped Classical
noncomputable section

/-- The first m mod k intervals have one extra vertex. -/
def cut (m k j : ℕ) := j*(m/k)+min j (m%k)

theorem cut_mono (m k : ℕ) : Monotone (cut m k) := fun _ _ le=>
  Nat.add_le_add (Nat.mul_le_mul_right _ le) (min_le_min_right _ le)

theorem cut_end (m k : ℕ) (hk : 0<k) : cut m k k=m := by
  simp [cut,min_eq_right (Nat.mod_lt m hk).le,Nat.add_comm,Nat.mod_add_div]

theorem width (m k j : ℕ) : cut m k (j+1)-cut m k j = m/k + if j<m%k then 1 else 0 := by
  unfold cut
  rw [Nat.succ_mul]
  generalize m/k=t
  by_cases h : j<m%k
  · rw [if_pos h,min_eq_left h,min_eq_left h.le]; omega
  · have le := Nat.le_of_not_gt h
    rw [if_neg h,min_eq_right (by omega),min_eq_right le]; omega

private theorem exists_index {m k : ℕ} (hk : 0<k) (r : Fin m) : ∃ j,r.val<cut m k (j+1) :=
  ⟨k-1,by rw [Nat.sub_add_cancel hk,cut_end _ _ hk]; exact r.isLt⟩

def index (m k : ℕ) (hk : 0<k) (r : Fin m) : ℕ := Nat.find (exists_index hk r)

theorem index_lt {m k : ℕ} (hk : 0<k) (r : Fin m) : index m k hk r<k := by
  have le := Nat.find_min' (exists_index hk r) (m:=k-1)
    (by rw [Nat.sub_add_cancel hk,cut_end _ _ hk]; exact r.isLt)
  unfold index; omega

theorem bounds {m k : ℕ} (hk : 0<k) (r : Fin m) :
    cut m k (index m k hk r)≤r.val ∧ r.val<cut m k (index m k hk r+1) := by
  refine ⟨?_,Nat.find_spec (exists_index hk r)⟩
  cases h : index m k hk r with
  | zero => simp [cut]
  | succ j =>
    have ne := Nat.find_min (exists_index hk r) (m:=j) (show j<index m k hk r by omega)
    exact le_of_not_gt ne

theorem index_iff {m k : ℕ} (hk : 0<k) (r : Fin m) (j : ℕ) :
    index m k hk r=j ↔ cut m k j≤r.val ∧ r.val<cut m k (j+1) := by
  constructor
  · rintro rfl; exact bounds hk r
  · intro inside
    have haveBounds := bounds hk r
    apply Nat.le_antisymm
    · by_contra! lt
      have := cut_mono m k (show j+1≤index m k hk r by omega); omega
    · by_contra! lt
      have := cut_mono m k (show index m k hk r+1≤j by omega); omega

theorem index_mono {m k : ℕ} (hk : 0<k) : Monotone (index m k hk) := by
  intro a b le
  by_contra! lt
  have := cut_mono m k (show index m k hk b+1≤index m k hk a by omega)
  have := bounds hk a; have := bounds hk b
  change a.val≤b.val at le
  omega

variable {V : Type*} [LinearOrder V]

def rank (W : Finset V) : W ≃ Fin W.card := (W.orderIsoOfFin rfl).symm.toEquiv.trans Fin.revPerm
def label (W : Finset V) (s : ℕ) (v : W) := index W.card (s+1) (by omega) (rank W v)

theorem label_bound (W : Finset V) (s : ℕ) (v : W) : label W s v≤s := by
  have := index_lt (m:=W.card) (k:=s+1) (by omega) (rank W v); exact Nat.le_of_lt_succ this

theorem label_reverse (W : Finset V) (s : ℕ) : Antitone (label W s) := by
  intro a b le
  apply index_mono
  exact Fin.rev_le_rev.mpr ((W.orderIsoOfFin rfl).symm.monotone le)

def vertices (W : Finset V) (s j : ℕ) : Finset V :=
  (W.attach.filter (fun v=>label W s v=j)).map (Function.Embedding.subtype _)

theorem mem_vertices (W : Finset V) (s j : ℕ) (v : V) :
    v∈vertices W s j ↔ ∃hv:v∈W,label W s ⟨v,hv⟩=j := by
  simp [vertices,mem_map]

theorem vertex_card (W : Finset V) (s : ℕ) (j : Fin (s+1)) :
    (vertices W s j.val).card=W.card/(s+1)+(if j.val<W.card%(s+1) then 1 else 0) := by
  rw [←width]
  rw [vertices,card_map,←Nat.card_Ico]
  apply card_bij (fun v _=>(rank W v).val)
  · intro v hv; exact mem_Ico.mpr ((index_iff _ _ _).mp (mem_filter.mp hv).2)
  · intro a _ b _ eq; exact (rank W).injective (Fin.ext eq)
  · intro r hr
    have le : cut W.card (s+1) (j.val+1)≤W.card := by
      exact (cut_mono W.card (s+1) j.isLt).trans_eq (cut_end _ _ (by omega))
    let t : Fin W.card := ⟨r,(mem_Ico.mp hr).2.trans_le le⟩
    refine ⟨(rank W).symm t,mem_filter.mpr ⟨mem_attach ..,?_⟩,by simp [t]⟩
    simpa [label] using (index_iff (by omega) t j.val).mpr (mem_Ico.mp hr)

end
end EvenDegeneracy.OrderedBlocks
