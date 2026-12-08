import KKEntropy.FlatCountsClock
import KKEntropy.FlatCountsBalance

namespace KKEntropy.Questions.FlatCounts
open Finset Function Module
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] (pick : P→Fin 3→L)

def sites (l : L) : Finset P := univ.filter fun p => ∃i,pick p i=l

def site (p : P) (i : Fin 3) : sites pick (pick p i) := ⟨p,mem_filter.mpr ⟨mem_univ _,i,rfl⟩⟩

def counts [DecidableEq P] (dim : L→ℕ) (x : ∀l,sites pick l→Fin (dim l)→K) (tag : P→ℕ) (n : ℕ) :
    Balance.Counts P := fun α p i =>
  Jets.assigned (x (pick p i)) (fun q => tag q.val) (fun q => α q.val) n (site pick p i)

def Connected : Prop := ∀ S : Finset P, S.Nonempty → S≠univ →
  ∃ p∈S,∃ q∉S,∃ i j,pick p i=pick q j

private def place (l : L) (q : sites pick l) : Fin 3 := (mem_filter.mp q.property).2.choose

private theorem pick_place (l : L) (q : sites pick l) : pick q.val (place pick l q)=l :=
  (mem_filter.mp q.property).2.choose_spec

/-- Regroup the three chosen incidences at each joint by their flat. -/
theorem sum_sites [Fintype L] (distinct : ∀p,Injective (pick p))
    {A : Type*} [AddCommMonoid A] (f : ∀ l,sites pick l→A) :
    (∑ p,∑i,f (pick p i) (site pick p i))=∑l,∑ q,f l q := by
  have cast {p : P} {l m : L} (e : l=m) (h : p∈sites pick l) (h' : p∈sites pick m) :
      HEq (⟨p,h⟩ : sites pick l) (⟨p,h'⟩ : sites pick m) := by subst m; rfl
  let e : (P × Fin 3) ≃ ((l : L) × sites pick l) :=
    { toFun := fun z => ⟨pick z.1 z.2,site pick z.1 z.2⟩
      invFun := fun z => (z.2.val,place pick z.1 z.2)
      left_inv := fun ⟨p,i⟩ => Prod.ext rfl (distinct p (pick_place pick (pick p i) (site pick p i)))
      right_inv := fun ⟨l,q⟩ => by
        apply Sigma.ext (pick_place pick l q)
        exact cast (pick_place pick l q) _ _ }
  simpa only [Fintype.sum_prod_type,Fintype.sum_sigma,e,Equiv.coe_fn_mk] using e.sum_comp (fun z => f z.1 z.2)

theorem counts_capacity [Fintype L] [DecidableEq P] (distinct : ∀p,Injective (pick p))
    (dim : L→ℕ) (x : ∀l,sites pick l→Fin (dim l)→K) (tag : P→ℕ) (inj : Injective tag)
    (n : ℕ) (α : P→ℤ) :
    (∑p,∑i,counts pick dim x tag n α p i) =
      ∑l,if (sites pick l).Nonempty then (n+dim l).choose (dim l) else 0 := by
  unfold counts
  rw [sum_sites pick distinct (fun l q => Jets.assigned (x l) (fun q => tag q.val) (fun q => α q.val) n q)]
  apply sum_congr rfl
  intro l _
  by_cases ne : (sites pick l).Nonempty
  · rw [if_pos ne]
    letI : Nonempty (sites pick l) := ne.to_subtype
    exact Jets.assigned_total _ _ (inj.comp Subtype.val_injective) _ _
  · rw [if_neg ne]
    letI : IsEmpty (sites pick l) := ⟨fun q => ne ⟨q.val,q.property⟩⟩
    simp

theorem count_le [DecidableEq P] (dim : L→ℕ) (x : ∀l,sites pick l→Fin (dim l)→K) (tag : P→ℕ) (inj : Injective tag)
    (n : ℕ) (α : P→ℤ) (p : P) (i : Fin 3) :
    counts pick dim x tag n α p i ≤ (n+dim (pick p i)).choose (dim (pick p i)) := by
  let l := pick p i
  letI : Nonempty (sites pick l) := ⟨site pick p i⟩
  rw [← Jets.assigned_total (x l) (fun q => tag q.val) (inj.comp Subtype.val_injective) (fun q => α q.val) n]
  exact single_le_sum (fun q _ => Nat.zero_le _) (mem_univ (site pick p i))

end
end KKEntropy.Questions.FlatCounts
