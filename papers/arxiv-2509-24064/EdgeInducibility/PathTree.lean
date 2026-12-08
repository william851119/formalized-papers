import EdgeInducibility.CopyCounting

namespace EdgeInducibility.PathTree
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ} {E W : Type*} [Fintype E] (value : E→Fin k→W)

/-- The embeddings still available after fixing the first t positions of a path. -/
def continuations (x : E) (t : ℕ) := univ.filter (fun y=>∀i:Fin k,i.val<t → value y i=value x i)
def children (x : E) (i : Fin k) := (continuations value x i.val).image (fun y=>value y i)
private def seen (k t : ℕ) := (univ:Finset (Fin k)).filter (fun i=>i.val<t)

private theorem agree {x y : E} {t j : ℕ} (h : y∈continuations value x t) (le : j≤t) :
    continuations value x j=continuations value y j := by
  have hc := (mem_filter.mp h).2
  ext z
  simp only [continuations,mem_filter,mem_univ,true_and]
  constructor
  · exact fun hz i hi=>(hz i hi).trans (hc i (by omega)).symm
  · exact fun hz i hi=>(hz i hi).trans (hc i (by omega))

private theorem partial_profile [Nonempty E] (t : ℕ) (ht : t≤k) :
    ∃ x : E,Fintype.card E≤(continuations value x t).card*∏i∈seen k t,(children value x i).card := by
  induction t with
  | zero =>
    exact ⟨Classical.arbitrary E,by simp [continuations,seen]⟩
  | succ t ih =>
    have lt : t<k := by omega
    obtain ⟨x,hx⟩ := ih (by omega)
    let j : Fin k := ⟨t,lt⟩
    let B := continuations value x t
    let C := B.image (fun y=>value y j)
    let fiber (v : W) := B.filter (fun y=>value y j=v)
    have self : x∈B := by simp [B,continuations]
    obtain ⟨v,hv,best⟩ := exists_max_image C (fun v=>(fiber v).card) ⟨_,mem_image_of_mem _ self⟩
    obtain ⟨y,hy,eq⟩ := mem_image.mp hv
    have count : B.card≤C.card*(fiber v).card := by
      have h := card_eq_sum_card_fiberwise (s:=B) (t:=C) (f:=fun y=>value y j) (fun _ h=>mem_image_of_mem _ h)
      calc B.card = ∑u∈C,(fiber u).card := h
           _ ≤ ∑_∈C,(fiber v).card := sum_le_sum best
           _ = _ := by simp
    have sets := agree value hy (j:=t) le_rfl
    have exactFiber : continuations value y (t+1)=fiber v := by
      ext z
      simp only [continuations,fiber,B,mem_filter,mem_univ,true_and]
      constructor
      · intro hz
        exact ⟨fun i hi=>(hz i (by omega)).trans ((mem_filter.mp hy).2 i hi),(hz j (by dsimp [j]; omega)).trans eq⟩
      · rintro ⟨old,now⟩ i hi
        by_cases before : i.val<t
        · exact (old i before).trans ((mem_filter.mp hy).2 i before).symm
        · have ij : i=j := Fin.ext (by change i.val=t; omega)
          subst i; exact now.trans eq.symm
    have product : ∏i∈seen k t,(children value x i).card=∏i∈seen k t,(children value y i).card := by
      apply prod_congr rfl
      intro i hi
      unfold children
      rw [agree value hy (le_of_lt (mem_filter.mp hi).2)]
    have insert : seen k (t+1)=insert j (seen k t) := by
      ext i
      simp only [seen,mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
      change i.val<t+1 ↔ i.val=t ∨ i.val<t
      omega
    have fresh : j∉seen k t := by simp [seen,j]
    have child : children value y j=C := by unfold children; exact congrArg (fun A=>A.image (fun z=>value z j)) sets.symm
    refine ⟨y,?_⟩
    rw [insert,prod_insert fresh,exactFiber,child]
    rw [product] at hx
    exact hx.trans ((Nat.mul_le_mul_right _ count).trans_eq (by ring))

/-- At least one completed path has a product of branching factors at least
the total number of ordered induced paths. -/
theorem profile [Nonempty E] (inj : Function.Injective value) :
    ∃ x : E,Fintype.card E≤∏i,(children value x i).card := by
  obtain ⟨x,h⟩ := partial_profile value k le_rfl
  have full : continuations value x k={x} := by
    ext z
    simp only [continuations,mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun hz=>inj (funext (fun i=>hz i i.isLt)),fun eq=>by subst z; simp⟩
  have all : seen k k=univ := by ext i; simp [seen]
  exact ⟨x,by simpa only [full,all,card_singleton,one_mul] using h⟩

end
end EdgeInducibility.PathTree
