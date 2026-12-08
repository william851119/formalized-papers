import BoxDichotomy.Canonical
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Positivity

namespace BoxDichotomy
open Finset
open scoped Classical
noncomputable section
variable {P : Type*} {V : P→Type*} [Fintype P] [∀i,Fintype (V i)]

def endpoints (B : Family P V) (j : P) : Finset ℝ :=
  univ.biUnion fun i=>univ.biUnion fun v : V i=>{(B i v).lo j,(B i v).hi j}

theorem lo_endpoint (B : Family P V) (i j : P) (v : V i) : (B i v).lo j∈endpoints B j := by
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨v,mem_univ _,mem_insert_self ..⟩⟩

theorem hi_endpoint (B : Family P V) (i j : P) (v : V i) : (B i v).hi j∈endpoints B j := by
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨v,mem_univ _,by simp⟩⟩

def endpointRank (s : Finset ℝ) (a : ℝ) := (s.filter (· < a)).card

theorem endpointRank_mono (s : Finset ℝ) : Monotone (endpointRank s) := by
  intro a b ab
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans_le ab⟩

theorem endpointRank_strict {s : Finset ℝ} {a b : ℝ} (ha : a∈s) (ab : a<b) :
    endpointRank s a < endpointRank s b := by
  apply card_lt_card
  apply Finset.ssubset_iff_of_subset (fun x hx=>mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_trans (mem_filter.mp hx).2 ab⟩) |>.mpr
  exact ⟨a,by simp [ha,ab]⟩

def lowerSlot (B : Family P V) (j : P) (a : ℝ) := (Fintype.card (V j)+1)*endpointRank (endpoints B j) a
def upperSlot (B : Family P V) (j : P) (a : ℝ) := lowerSlot B j a+Fintype.card (V j)
def anchor (B : Family P V) (i : P) (v : V i) := lowerSlot B i ((B i v).lo i)+(Fintype.equivFin (V i) v).val

theorem slot_mono (B : Family P V) (j : P) : Monotone (lowerSlot B j) :=
  fun _ _ ab=>Nat.mul_le_mul_left _ (endpointRank_mono _ ab)

theorem slot_gap (B : Family P V) (j : P) {a b : ℝ} (ha : a∈endpoints B j) (ab : a<b) :
    upperSlot B j a < lowerSlot B j b := by
  have gap := Nat.mul_le_mul_left (Fintype.card (V j)+1) (endpointRank_strict ha ab)
  change (_+1)*(endpointRank (endpoints B j) a + 1)≤_ at gap
  rw [Nat.mul_add,Nat.mul_one] at gap
  exact gap

theorem anchor_range (B : Family P V) (i : P) (v : V i) :
    lowerSlot B i ((B i v).lo i)≤anchor B i v ∧ anchor B i v≤upperSlot B i ((B i v).lo i) := by
  exact ⟨Nat.le_add_right ..,Nat.add_le_add_left (Fintype.equivFin (V i) v).isLt.le _⟩

theorem anchor_injective (B : Family P V) (i : P) : Function.Injective (anchor B i) := by
  intro v w eq
  rcases lt_trichotomy ((B i v).lo i) ((B i w).lo i) with lt|same|gt
  · have gap := slot_gap B i (lo_endpoint B i i v) lt
    have bad := (lt_of_le_of_lt (anchor_range B i v).2 gap).trans_le (anchor_range B i w).1
    exact False.elim (bad.ne eq)
  · apply (Fintype.equivFin (V i)).injective
    apply Fin.ext
    simpa [anchor,same] using eq
  · have gap := slot_gap B i (lo_endpoint B i i w) gt
    have bad := (lt_of_le_of_lt (anchor_range B i w).2 gap).trans_le (anchor_range B i v).1
    exact False.elim (bad.ne eq.symm)

/-- Replace each distinct endpoint by an ordered block of slots. Closed intervals
are enlarged across the block, while each fixed coordinate gets a separate slot. -/
def separate (B : Family P V) : Family P V := fun i v=>{
  lo j := if j=i then (anchor B i v:ℝ) else (lowerSlot B j ((B i v).lo j):ℝ)
  hi j := if j=i then (anchor B i v:ℝ) else (upperSlot B j ((B i v).hi j):ℝ)
  valid j := by
    split
    · simp_all
    · exact_mod_cast (slot_mono B j ((B i v).valid j)).trans (Nat.le_add_right ..) }

theorem separate_separated (B : Family P V) (dir : HasDirections B canonical) : Separated (separate B) := by
  constructor
  · intro i v
    ext j
    by_cases eq : j=i
    · simp [separate,canonical,eq]
    · have inDirection : j∈(B i v).directions := by rw [dir]; simp [canonical,eq]
      have gap := slot_gap B j (lo_endpoint B i j v) ((B i v).mem_directions j |>.mp inDirection)
      have lt : lowerSlot B j ((B i v).lo j)<upperSlot B j ((B i v).hi j) :=
        (lt_of_le_of_lt (Nat.le_add_right ..) gap).trans_le (Nat.le_add_right ..)
      simpa [separate,canonical,eq] using lt
  · intro i v w eq
    apply anchor_injective B i
    simpa [separate] using eq

omit [∀i,Fintype (V i)] in
theorem canonical_edge (B : Family P V) (dir : HasDirections B canonical) (v : ∀i,V i) :
    Edge B v ↔ ∀ i j, (B i (v i)).lo j ≤ (B j (v j)).lo j ∧ (B j (v j)).lo j ≤ (B i (v i)).hi j := by
  constructor
  · rintro ⟨x,h⟩ i j
    have flat : (B j (v j)).hi j ≤ (B j (v j)).lo j := by
      apply le_of_not_gt
      intro lt
      have hit := ((B j (v j)).mem_directions j).mpr lt
      rw [dir j (v j)] at hit
      simp [canonical] at hit
    have eq := le_antisymm ((h j j).2.trans flat) (h j j).1
    simpa only [←eq] using h i j
  · exact fun h=>⟨fun j=>(B j (v j)).lo j,h⟩

theorem separate_edge (B : Family P V) (dir : HasDirections B canonical) (v : ∀i,V i) :
    Edge (separate B) v ↔ Edge B v := by
  rw [canonical_edge _ (separate_separated B dir).1,canonical_edge _ dir]
  apply forall_congr' fun i=>forall_congr' fun j=>?_
  by_cases same : j=i
  · subst j
    simp [separate,(B i (v i)).valid i]
  · simp only [separate,if_neg same,ite_true,Nat.cast_le]
    let a := (B i (v i)).lo j
    let b := (B i (v i)).hi j
    let p := (B j (v j)).lo j
    obtain ⟨low,high⟩ := anchor_range B j (v j)
    constructor
    · rintro ⟨l,h⟩
      constructor
      · by_contra! bad
        exact (not_lt_of_ge l) (high.trans_lt (slot_gap B j (lo_endpoint B j j (v j)) bad))
      · by_contra! bad
        exact (not_lt_of_ge h) ((slot_gap B j (hi_endpoint B i j (v i)) bad).trans_le low)
    · rintro ⟨l,h⟩
      exact ⟨(slot_mono B j l).trans low,high.trans (Nat.add_le_add_right (slot_mono B j h) _)⟩

end
end BoxDichotomy
