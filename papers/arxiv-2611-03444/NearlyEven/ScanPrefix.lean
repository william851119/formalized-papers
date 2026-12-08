import NearlyEven.Greedy

namespace NearlyEven.Scan
open Finset EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {V : Type*} [LinearOrder V] {k : ℕ}

def past (L : Fin k→Option V) (n : ℕ) : Finset V :=
  univ.biUnion (fun i=>if i.val<n then (L i).toFinset else ∅)

theorem mem_past {L : Fin k→Option V} {n : ℕ} {v : V} :
    v∈past L n ↔ ∃i : Fin k,i.val<n ∧ L i=some v := by
  simp only [past,mem_biUnion,mem_univ,true_and]
  apply exists_congr; intro i
  by_cases h : i.val<n <;> simp [h,Option.mem_def]

@[simp] theorem past_zero (L : Fin k→Option V) : past L 0=∅ := by ext; simp [mem_past]

theorem past_mono (L : Fin k→Option V) : Monotone (past L) :=
  fun _ _ h _ m=>by obtain ⟨i,lt,eq⟩ := mem_past.mp m; exact mem_past.mpr ⟨i,lt_of_lt_of_le lt h,eq⟩

theorem past_succ (L : Fin k→Option V) (i : Fin k) :
    past L (i.val+1)=(L i).toFinset∪past L i.val := by
  ext v; simp only [mem_past,mem_union,Option.mem_toFinset,Option.mem_def]
  constructor
  · rintro ⟨j,lt,eq⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp lt) with l|same
    · exact Or.inr ⟨j,l,eq⟩
    · exact Or.inl ((Fin.ext same : j=i) ▸ eq)
  · rintro (eq|⟨j,lt,eq⟩)
    · exact ⟨i,Nat.lt_succ_self _,eq⟩
    · exact ⟨j,by omega,eq⟩

def Prefix (S : Finset V) (b : Labels V) (L : Fin k→Option V) :=
  ∀i,choice S b (past L i.val)=L i

def transcript (S : Finset V) (b : Labels V) (k : ℕ) (i : Fin k) := pivot S b i.val

theorem prefix_state {S : Finset V} {b : Labels V} {L : Fin k→Option V} (h : Prefix S b L)
    {j : ℕ} (hj : j≤k) : state S b j=past L j := by
  induction j with
  | zero=>simp [state]
  | succ j ih=>
    let i : Fin k := ⟨j,by omega⟩
    rw [state_step,show pivot S b j=L i by rw [pivot,ih (by omega)];exact h i,past_succ L i]
    cases L i <;> simp [ih (by omega),i]

theorem prefix_iff {S : Finset V} {b : Labels V} (L : Fin k→Option V) :
    Prefix S b L ↔ transcript S b k=L := by
  constructor
  · intro h; funext i
    unfold transcript pivot
    rw [prefix_state h i.isLt.le,h i]
  · rintro rfl
    have states (j : ℕ) (hj : j≤k) : past (transcript S b k) j=state S b j := by
      induction j with
      | zero=>simp [state]
      | succ j ih=>
        let i : Fin k := ⟨j,by omega⟩
        rw [past_succ _ i,state_step,ih (by omega)]
        change (pivot S b j).toFinset ∪ state S b j=_
        cases pivot S b j <;> simp
    exact fun i=>by rw [states _ i.isLt.le];rfl

theorem prefix_injective {S : Finset V} {b : Labels V} {L : Fin k→Option V} (h : Prefix S b L)
    {i j : Fin k} {v : V} (ei : L i=some v) (ej : L j=some v) : i=j := by
  have distinct {a b' : Fin k} (lt : a<b') (a1 : L a=some v) (a2 : L b'=some v) : False :=
    (mem_sdiff.mp ((choice_some ..).mp ((h b').trans a2)).1).2 (mem_past.mpr ⟨a,lt,a1⟩)
  exact le_antisymm (le_of_not_gt (fun h=>distinct h ej ei)) (le_of_not_gt (fun h=>distinct h ei ej))

theorem prefix_shrink {S X : Finset V} {b : Labels V} {L : Fin k→Option V}
    (h : Prefix S b L) (off : Disjoint X (past L k)) : Prefix (S\X) b L := by
  intro j
  rcases e : L j with _|v
  · exact (choice_none ..).mpr (fun w hw=>(choice_none ..).mp ((h j).trans e) w (by simpa only [mem_sdiff] using ⟨(mem_sdiff.mp (mem_sdiff.mp hw).1).1,(mem_sdiff.mp hw).2⟩))
  · obtain ⟨m,z,first⟩ := (choice_some ..).mp ((h j).trans e)
    have outside : v∉X := fun inX=>Finset.disjoint_left.mp off inX (mem_past.mpr ⟨j,j.isLt,e⟩)
    exact (choice_some ..).mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,outside⟩,(mem_sdiff.mp m).2⟩,
      z,fun w hw=>first w (mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hw).1).1,(mem_sdiff.mp hw).2⟩)⟩

end
end NearlyEven.Scan
