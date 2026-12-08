import NearlyEven.Basic
import NearlyEven.Inversions

namespace NearlyEven.Scan
open Finset EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {V : Type*} [LinearOrder V]

/-- The accumulated selected set suffices to evaluate every current label. -/
abbrev Labels (V : Type*) := Finset V→V→Bit

def choice (S : Finset V) (b : Labels V) (T : Finset V) : Option V :=
  let Z := (S\T).filter (fun v=>b T v=0)
  if h : Z.Nonempty then some (Z.min' h) else none

theorem choice_some (S : Finset V) (b : Labels V) (T : Finset V) (v : V) :
    choice S b T=some v ↔ v∈S\T ∧ b T v=0 ∧ ∀w∈S\T,w<v→b T w=1 := by
  unfold choice
  dsimp only
  split
  next ne =>
    let Z := (S\T).filter (fun x=>b T x=0)
    have first : Z.min' ne∈Z := min'_mem ..
    constructor
    · intro e; cases Option.some.inj e
      obtain ⟨m,z⟩ := mem_filter.mp first
      refine ⟨m,z,fun w hw lt=>?_⟩
      rcases bit_cases (b T w) with h|h
      · exact False.elim ((not_lt_of_ge (min'_le _ w (mem_filter.mpr ⟨hw,h⟩))) lt)
      · exact h
    · rintro ⟨m,z,sm⟩
      congr 1
      apply le_antisymm (min'_le _ v (mem_filter.mpr ⟨m,z⟩))
      by_contra! h
      have := sm _ (mem_filter.mp first).1 h
      exact zero_ne_one ((mem_filter.mp first).2.symm.trans this)
  next empty =>
    simp only [reduceCtorEq,false_iff]
    rintro ⟨m,z,_⟩
    exact empty ⟨v,mem_filter.mpr ⟨m,z⟩⟩

theorem choice_none (S : Finset V) (b : Labels V) (T : Finset V) :
    choice S b T=none ↔ ∀w∈S\T,b T w=1 := by
  unfold choice; dsimp only; split
  next ne =>
    simp only [reduceCtorEq,false_iff]
    obtain ⟨v,m⟩ := ne
    obtain ⟨h,z⟩ := mem_filter.mp m
    exact fun f=>zero_ne_one (z.symm.trans (f v h))
  next no =>
    simp only [true_iff]
    intro w hw
    rcases bit_cases (b T w) with z|o
    · exact False.elim (no ⟨w,mem_filter.mpr ⟨hw,z⟩⟩)
    · exact o

def state (S : Finset V) (b : Labels V) : ℕ→Finset V
  | 0=>∅
  | n+1=>match choice S b (state S b n) with
    | none=>state S b n
    | some v=>insert v (state S b n)

def pivot (S : Finset V) (b : Labels V) (n : ℕ) := choice S b (state S b n)

theorem state_step (S : Finset V) (b : Labels V) (n : ℕ) :
    state S b (n+1)=match pivot S b n with
      | none=>state S b n
      | some v=>insert v (state S b n) := rfl

theorem state_sub (S : Finset V) (b : Labels V) (n : ℕ) : state S b n⊆S := by
  induction n with
  | zero=>simp [state]
  | succ n ih=>
    rw [state_step]; split
    · exact ih
    next v eq=>exact insert_subset (mem_sdiff.mp ((choice_some ..).mp eq).1).1 ih

theorem state_mono (S : Finset V) (b : Labels V) : Monotone (state S b) := by
  apply monotone_nat_of_le_succ
  intro n; rw [state_step]; split
  · exact le_rfl
  · exact subset_insert ..

theorem stationary {S : Finset V} {b : Labels V} {r : ℕ} (stop : pivot S b r=none) :
    ∀ k,state S b (r+k)=state S b r := by
  intro k; induction k with
  | zero=>simp
  | succ k ih=>rw [←Nat.add_assoc,state_step]; simp [pivot,ih,show choice S b (state S b r)=none from stop]

theorem reach_stop (S : Finset V) (b : Labels V) (n : ℕ) (enough : S.card≤n) : pivot S b n=none := by
  by_contra bad
  have live (i : ℕ) (hi : i<n) : pivot S b i≠none := by
    intro off
    have e := stationary off (n-i); rw [Nat.add_sub_of_le hi.le] at e
    exact bad (by simpa only [pivot,e] using off)
  have card (j : ℕ) (hj : j≤n) : (state S b j).card=j := by
    induction j with
    | zero=>simp [state]
    | succ j ih=>
      obtain ⟨w,e⟩ := Option.ne_none_iff_exists'.mp (live j (by omega))
      rw [state_step,e,card_insert_of_notMem (mem_sdiff.mp ((choice_some ..).mp e).1).2,ih (by omega)]
  have full : state S b n=S := eq_of_subset_of_card_le (state_sub ..) (by rw [card n le_rfl];exact enough)
  exact bad ((choice_none ..).mpr (by simp [full]))

def remaining (S : Finset V) (b : Labels V) := S\state S b S.card

theorem terminal (S : Finset V) (b : Labels V) (v : V) (hv : v∈remaining S b) :
    b (state S b S.card) v=1 := (choice_none ..).mp (reach_stop S b S.card le_rfl) v hv

theorem run (G : SimpleGraph V) (initial : V→Bit) (S : Finset V) (n : ℕ) :
    Run G S initial (S\state S (labelAfter G initial) n) (labelAfter G initial (state S (labelAfter G initial) n)) := by
  let b := labelAfter G initial
  induction n with
  | zero=>simp [state,Run.refl]
  | succ n ih=>
    rw [state_step]; split
    next=>exact ih
    next v e=>
      obtain ⟨m,legal,_⟩ := (choice_some ..).mp e
      have notin := (mem_sdiff.mp m).2
      have same : S\insert v (state S b n)=(S\state S b n).erase v := by ext; simp; tauto
      have labels : labelAfter G initial (insert v (state S b n))=flip G (b (state S b n)) v := by
        funext w; simp [b,labelAfter,flip,sum_insert notin]; abel
      rw [same,labels]
      exact ih.trans (.step v m legal (.refl ..))

end
end NearlyEven.Scan
