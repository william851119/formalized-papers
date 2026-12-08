import EvenDegeneracy.Random.Transform

namespace EvenDegeneracy.Random.Bipartite
open Finset CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {n m : ℕ}

abbrev Graph (n m : ℕ) := Fin n × Fin m → Bit
def rows (x : Graph n m) (a : Fin n) : Bit := ∑b,x (a,b)
def cols (x : Graph n m) (b : Fin m) : Bit := ∑a,x (a,b)

theorem total_parity (x : Graph n m) : (∑a,rows x a)=∑b,cols x b := sum_comm

/-- Definition 3.15. -/
def Balanced {r : ℕ} (C : Fin r→Finset (Fin n)) := ∀i j,(C i).card≤(C j).card+1

def rowSet (m : ℕ) (a : Fin n) : Finset (Fin n × Fin m) := {a} ×ˢ univ

theorem disjoint_layered {I : Type*} [DecidableEq I] {η : ℝ} {r : ℕ} (A : Fin r→Finset I)
    (disj : ∀j k,j≠k → Disjoint (A j) (A k)) (large : ∀j,η≤((A j).card:ℝ)) : Layered η A := by
  induction r with
  | zero => trivial
  | succ r ih =>
    have eq : fresh A=A 0 := by
      ext i
      simp only [fresh,mem_sdiff,mem_biUnion,mem_univ,true_and]
      exact ⟨And.left,fun hi=>⟨hi,fun ⟨j,hj⟩=>disjoint_left.mp (disj 0 j.succ (Fin.succ_ne_zero j).symm) hi hj⟩⟩
    exact ⟨eq ▸ large 0,ih _ (fun i j hij=>disj _ _ (Fin.succ_injective _ |>.ne hij)) (fun i=>large i.succ)⟩

theorem rowSet_layered (n m : ℕ) : Layered (m:ℝ) (rowSet (n:=n) m) := by
  apply disjoint_layered
  · intro a b ne
    rw [disjoint_left]
    rintro ⟨i,j⟩ h h'
    simp only [rowSet,mem_product,mem_singleton,mem_univ,and_true] at h h'
    exact ne (h.symm.trans h')
  · simp [rowSet]

theorem rows_uniform {p : ℝ} (hp : 0≤p) (hq : p≤1) (n m : ℕ)
    (small : (n:ℝ)*Real.exp (-2*m*pStar p)<1) :
    UniformBits (n*Real.exp (-2*m*pStar p)) (push (iidBits p hp hq (Fin n × Fin m)) rows) := by
  have eq : parityVector (rowSet (n:=n) m)=rows := by
    funext x a
    simp [parityVector,rowSet,rows]
  rw [←eq]
  exact lemma3_9 hp hq _ (rowSet_layered ..) small

/-- The row labels in the designated half witnessing different neighborhoods of adjacent columns. -/
def witnesses (side : Fin n→ℕ) (x : Graph n (m+1)) (i : Fin m) : Finset (Fin n) :=
  univ.filter (fun a=>side a=i.val%2 ∧ x (a,i.castSucc)≠x (a,i.succ))

def separated (side : Fin n→ℕ) (x : Graph n (m+1)) := ∀i,(witnesses side x i).Nonempty

/-- Exchange the two edge indicators in row a. -/
def swapAt (i : Fin m) (a : Fin n) (x : Graph n (m+1)) : Graph n (m+1) :=
  fun ab=>if ab.1=a then x (a,Equiv.swap i.castSucc i.succ ab.2) else x ab

theorem swapAt_involutive (i : Fin m) (a : Fin n) : Function.Involutive (swapAt i a) := by
  intro x
  funext ⟨v,b⟩
  by_cases eq : v=a <;> simp [swapAt,eq]

theorem swapAt_rows (i : Fin m) (a : Fin n) (x : Graph n (m+1)) : rows (swapAt i a x)=rows x := by
  funext v
  by_cases eq : v=a
  · subst v
    simp only [rows,swapAt,if_true]
    exact Equiv.sum_comp (Equiv.swap i.castSucc i.succ) (fun b=>x (a,b))
  · simp [rows,swapAt,eq]

theorem swapAt_mass {p : ℝ} (hp : 0≤p) (hq : p≤1) (i : Fin m) (a : Fin n) (x : Graph n (m+1)) :
    (iidBits p hp hq _).mass (swapAt i a x) = (iidBits p hp hq _).mass x := by
  simp only [iidBits,Fintype.prod_prod_type]
  apply prod_congr rfl
  intro v _
  by_cases eq : v=a
  · subst v
    simp only [swapAt,if_true]
    exact Equiv.prod_comp (Equiv.swap i.castSucc i.succ) (fun b=>bitMass p (x (a,b)))
  · simp [swapAt,eq]

private theorem separate_indices (i j : Fin m) (diff : i≠j) (side : i.val%2=j.val%2) :
    (j.castSucc≠i.castSucc ∧ j.castSucc≠i.succ) ∧ (j.succ≠i.castSucc ∧ j.succ≠i.succ) := by
  have h : i.val≠j.val := fun eq=>diff (Fin.ext eq)
  simp only [ne_eq,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
  omega

theorem swapAt_witnesses (side : Fin n→ℕ) (x : Graph n (m+1)) (i : Fin m) (a : Fin n)
    (member : a∈witnesses side x i) (j : Fin m) :
    witnesses side (swapAt i a x) j = witnesses side x j := by
  ext v
  simp only [witnesses,mem_filter,mem_univ,true_and]
  by_cases eq : v=a
  · subst v
    by_cases same : i=j
    · subst j
      simp [swapAt,ne_comm]
    · by_cases active : side a=j.val%2
      · have h := (mem_filter.mp member).2.1
        obtain ⟨⟨aa,ab⟩,⟨ba,bb⟩⟩ := separate_indices i j same (h.symm.trans active)
        simp [swapAt,Equiv.swap_apply_of_ne_of_ne aa ab,Equiv.swap_apply_of_ne_of_ne ba bb]
      · simp [active]
  · simp [swapAt,eq]

/-- The first witness is unchanged by the swap, so this operation is its own inverse. -/
def switch (side : Fin n→ℕ) (i : Fin m) (x : Graph n (m+1)) :=
  if h : (witnesses side x i).Nonempty then swapAt i ((witnesses side x i).min' h) x else x

theorem switch_witnesses (side : Fin n→ℕ) (i j : Fin m) (x : Graph n (m+1)) :
    witnesses side (switch side i x) j = witnesses side x j := by
  unfold switch
  split
  · exact swapAt_witnesses side x i _ (min'_mem ..) j
  · rfl

theorem switch_involutive (side : Fin n→ℕ) (i : Fin m) : Function.Involutive (switch side i) := by
  intro x
  by_cases live : (witnesses side x i).Nonempty
  · have same := switch_witnesses side i i x
    rw [switch,same,dif_pos live]
    rw [switch,dif_pos live]
    exact swapAt_involutive ..
  · simp [switch,live]

end
end EvenDegeneracy.Random.Bipartite
