import BoxDichotomy.Incidence
import Mathlib.Tactic.Linarith

namespace BoxDichotomy
open Finset
open scoped Classical
noncomputable section
variable {P D : Type*} {V : P→Type*}

def atPoint (F : Finset D) (c : ℝ) : Box D where
  lo _ := c
  hi j := if j∈F then c+1 else c
  valid j := by split <;> linarith

theorem atPoint_dir [Fintype D] (F : Finset D) (c : ℝ) : (atPoint F c).directions=F := by
  ext j
  by_cases h : j∈F <;> simp [atPoint,h]

def originFamily (F : P→Finset D) (A : ∀i,Finset (V i)) : Family D V :=
  fun i v=>atPoint (F i) (if v∈A i then 0 else 3)

theorem origin_edge [Nonempty D] (F : P→Finset D) (A : ∀i,Finset (V i))
    (v : ∀i,V i) (hit : ∃j,v j∈A j) : Edge (originFamily F A) v ↔ ∀i,v i∈A i := by
  constructor
  · rintro ⟨x,h⟩ i
    by_contra no
    obtain ⟨j,yes⟩ := hit
    let k := Classical.arbitrary D
    have lo := (h i k).1
    have hi := (h j k).2
    simp only [originFamily,atPoint,if_neg no,if_pos yes] at lo hi
    split at hi <;> linarith
  · intro h
    refine ⟨fun _=>0,fun i j=>?_⟩
    by_cases hj : j∈F i <;> simp [originFamily,atPoint,h i,hj]

theorem origin_lower [Fintype P] [Fintype D] [Nonempty D] (F : P→Finset D) (n : P→ℕ)
    (a b : P) (ab : a≠b) {t : ℕ} (ht : 0<t) (enough : t-1≤n a) :
    (t-1)*(∏i∈univ.erase a,n i)≤z F n t := by
  classical
  obtain ⟨T,_,size⟩ := exists_subset_card_eq (s:=(univ:Finset (Fin (n a))))
    (by simpa only [card_univ,Fintype.card_fin] using enough)
  let A : ∀i,Finset (Fin (n i)) := Function.update (fun _=>univ) a T
  let B := originFamily F A
  have outside (i : P) (h : i≠a) : A i=univ := Function.update_of_ne h ..
  have inside : A a=T := Function.update_self ..
  have edges (v : ∀i,Fin (n i)) : Edge B v ↔ ∀i,v i∈A i :=
    origin_edge F A v ⟨b,by simp [outside b ab.symm]⟩
  have dir : HasDirections B F := fun i v=>atPoint_dir _ _
  have free : Free B t := by
    rintro ⟨S,cs,full⟩
    have pick (i : P) : (S i).Nonempty := card_pos.mp (by rw [cs]; exact ht)
    let w (i : P) := (pick i).choose
    have sub : S a⊆T := by
      intro u hu
      let v := Function.update w a u
      have mem (i : P) : v i∈S i := by
        by_cases eq : i=a
        · subst i; simpa [v] using hu
        · simpa only [v,Function.update_of_ne eq] using (pick i).choose_spec
      simpa [v,inside] using (edges v).mp (full v mem) a
    have h := card_le_card sub
    rw [cs,size] at h
    omega
  have eq : (univ.filter (Edge B))=Fintype.piFinset A := by
    ext v
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset,edges]
  have count : edgeCount B=(t-1)*(∏i∈univ.erase a,n i) := by
    rw [edgeCount,eq,Fintype.card_piFinset,←prod_erase_mul _ _ (mem_univ a),inside,size,mul_comm]
    congr 1
    exact prod_congr rfl fun i hi=>by simp [outside i (ne_of_mem_erase hi)]
  exact count ▸ le_z B dir free

theorem balanced_lower [Fintype P] [Fintype D] [Nonempty D] [Nontrivial P]
    (F : P→Finset D) {n t : ℕ} (ht : 0<t) (enough : t-1≤n) :
    (t-1)*n^(Fintype.card P-1)≤z F (fun _=>n) t := by
  let a := Classical.arbitrary P
  obtain ⟨b,ne⟩ := exists_ne a
  simpa using origin_lower F (fun _=>n) a b ne.symm ht enough

end
end BoxDichotomy
