import BrownErdosSos.NibbleSampling
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace BrownErdosSos.Nibble
open Finset
open scoped Classical
noncomputable section
variable {X : Type*}

/-- All coin configurations agreeing on U give the same event. -/
def Reads (U : Finset X) (A : Finset X→Prop) := ∀T T' : Finset X,T∩U=T'∩U → (A T ↔ A T')

theorem Reads.mono {U V : Finset X} {A : Finset X→Prop} (read : Reads U A) (sub : U⊆V) : Reads V A := by
  intro T T' eq
  apply read
  ext x
  have h := Finset.ext_iff.mp eq x
  simp only [mem_inter] at h ⊢
  grind

theorem Reads.all {L : Type*} (I : Finset L) (U : L→Finset X) (A : L→Finset X→Prop)
    (read : ∀i∈I,Reads (U i) (A i)) : Reads (I.biUnion U) (fun T=>∀i∈I,A i T) := by
  intro T T' eq
  exact forall_congr' (fun i=>forall_congr' (fun hi=>(read i hi).mono (subset_biUnion_of_mem U hi) T T' eq))

theorem powerset_split (U V : Finset X) (dis : Disjoint U V) (F : Finset X→ℝ) :
    ∑T∈(U∪V).powerset,F T=∑A∈U.powerset,∑B∈V.powerset,F (A∪B) := by
  rw [←sum_product']
  apply sum_bij' (fun T _=>(T∩U,T∩V)) (fun p _=>p.1∪p.2)
  · intro T _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  · intro p hp
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp (mem_product.mp hp).1)
      (mem_powerset.mp (mem_product.mp hp).2))
  · intro T h
    have sub := mem_powerset.mp h
    ext x
    simp only [mem_inter,mem_union]
    grind
  · intro p h
    obtain ⟨A,B⟩ := p
    obtain ⟨ha,hb⟩ := mem_product.mp h
    have sa := mem_powerset.mp ha
    have sb := mem_powerset.mp hb
    have empty := Finset.disjoint_left.mp dis
    apply Prod.ext <;> ext x <;> simp only [mem_inter,mem_union] <;> grind
  · intro T h
    have sub := mem_powerset.mp h
    congr 1; ext x; simp only [mem_inter,mem_union]; grind

theorem weight_split {U V A B : Finset X} (p : X→ℝ) (dis : Disjoint U V) (ha : A⊆U) (hb : B⊆V) :
    weight (U∪V) p (A∪B)=weight U p A*weight V p B := by
  have sd : (U∪V)\(A∪B)=(U\A)∪(V\B) := by
    have hd := Finset.disjoint_left.mp dis
    ext x; simp only [mem_sdiff,mem_union]; grind
  simp only [weight,sd,prod_union (dis.mono ha hb),prod_union (dis.mono sdiff_subset sdiff_subset)]
  ac_rfl

theorem split_prob {U V : Finset X} (p : X→ℝ) (dis : Disjoint U V) (A B : Finset X→Prop)
    (readA : Reads U A) (readB : Reads V B) :
    prob (U∪V) p (fun T=>A T ∧ B T)=prob U p A*prob V p B := by
  unfold prob
  rw [powerset_split _ _ dis,sum_mul]
  refine sum_congr rfl (fun T hT=>?_ )
  rw [mul_sum]
  refine sum_congr rfl (fun R hR=>?_ )
  have ht := mem_powerset.mp hT
  have hr := mem_powerset.mp hR
  have d := Finset.disjoint_left.mp dis
  have a := readA (T∪R) T (by ext x; simp only [mem_inter,mem_union]; grind)
  have b := readB (T∪R) R (by ext x; simp only [mem_inter,mem_union]; grind)
  rw [weight_split p dis ht hr]
  by_cases ta : A T <;> by_cases rb : B R <;> simp [a,b,ta,rb]

theorem prob_restrict {E U : Finset X} (p : X→ℝ) (sub : U⊆E) (A : Finset X→Prop)
    (read : Reads U A) : prob E p A=prob U p A := by
  let V := E\U
  have split := split_prob p (disjoint_sdiff_self_right : Disjoint U V) A (fun _=>True) read
    (fun _ _ _=>Iff.rfl)
  have all : U∪V=E := union_sdiff_of_subset sub
  rw [all] at split
  simpa only [prob,and_true,if_true,prob_total,mul_one] using split

theorem prob_pair {E U V : Finset X} (p : X→ℝ) (subU : U⊆E) (subV : V⊆E) (dis : Disjoint U V)
    (A B : Finset X→Prop) (readA : Reads U A) (readB : Reads V B) :
    prob E p (fun T=>A T ∧ B T)=prob E p A*prob E p B := by
  rw [prob_restrict p subU A readA,prob_restrict p subV B readB,←split_prob p dis A B readA readB]
  exact prob_restrict p (union_subset subU subV) _ (fun T T' eq=>
    and_congr (readA.mono subset_union_left T T' eq) (readB.mono subset_union_right T T' eq))

theorem prob_independent {L : Type*} (E : Finset X) (p : X→ℝ) (I : Finset L) (U : L→Finset X)
    (A : L→Finset X→Prop) (sub : ∀i∈I,U i⊆E) (read : ∀i∈I,Reads (U i) (A i))
    (dis : (I : Set L).Pairwise (fun i j=>Disjoint (U i) (U j))) :
    prob E p (fun T=>∀i∈I,A i T)=∏i∈I,prob E p (A i) := by
  induction I using Finset.induction_on with
  | empty => simp [prob,prob_total]
  | @insert i I fresh ih =>
    have js (j : L) (hj : j∈I) := sub j (mem_insert_of_mem hj)
    have jr (j : L) (hj : j∈I) := read j (mem_insert_of_mem hj)
    have jd : (I : Set L).Pairwise (fun i j=>Disjoint (U i) (U j)) :=
      fun _ ha _ hb ne=>dis (mem_insert_of_mem ha) (mem_insert_of_mem hb) ne
    have di : Disjoint (U i) (I.biUnion U) := by
      rw [Finset.disjoint_left]
      intro x hi h
      obtain ⟨j,hj,hx⟩ := mem_biUnion.mp h
      exact Finset.disjoint_left.mp (dis (mem_insert_self ..) (mem_insert_of_mem hj) (fun e=>fresh (e ▸ hj))) hi hx
    simp only [forall_mem_insert,prod_insert fresh]
    rw [prob_pair p (sub i (mem_insert_self ..)) (biUnion_subset.mpr js) di _ _
      (read i (mem_insert_self ..)) (Reads.all I U A jr),ih js jr jd]

end
end BrownErdosSos.Nibble
