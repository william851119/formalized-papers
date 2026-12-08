import NearlyEven.BitProduct

namespace NearlyEven
open Finset EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def Depends (T : Finset I) (E : (I→Bit)→Prop) := ∀ x y, (∀i∈T,x i=y i) → (E x ↔ E y)

theorem split_event (θ : I→ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1) (T : Finset I)
    (A : (↥T→Bit)→Prop) (B : ({i : I // i∉T}→Bit)→Prop) :
    prob (bitPi θ lo hi) (fun x=>A (fun i=>x i) ∧ B (fun i=>x i)) =
    prob (bitPi (fun i:↥T=>θ i) (fun i=>lo i) (fun i=>hi i)) A *
    prob (bitPi (fun i:{i : I // i∉T}=>θ i) (fun i=>lo i) (fun i=>hi i)) B := by
  rw [prob_indicator,bitPi_split _ _ _ T,prob_indicator,prob_indicator,mul_sum]
  apply sum_congr rfl
  intro v _
  have inside (u : ↥T → Bit) : (fun i:↥T=>merge T u v i)=u := funext (merge_inside T u v)
  have outside (u : ↥T → Bit) : (fun i:{i : I // i∉T}=>merge T u v i)=v :=
    funext (fun i=>merge_outside T u v i i.property)
  simp only [inside,outside]
  by_cases hit : B v <;> simp [hit,mul_comm]

theorem independent_events (θ : I→ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1) (T : Finset I)
    (E F : (I→Bit)→Prop) (e : Depends T E) (f : Depends (univ \ T) F) :
    prob (bitPi θ lo hi) (fun x=>E x ∧ F x) = prob (bitPi θ lo hi) E * prob (bitPi θ lo hi) F := by
  let A (u : ↥T → Bit) := E (merge T u (fun _=>0))
  let B (v : {i : I // i∉T} → Bit) := F (merge T (fun _=>0) v)
  have a (x : I→Bit) : E x ↔ A (fun i=>x i) := e _ _ (fun i hi => by simp [merge,hi])
  have b (x : I→Bit) : F x ↔ B (fun i=>x i) := f _ _ (fun i hi => by simp [merge,(mem_sdiff.mp hi).2])
  have both := split_event θ lo hi T A B
  have left := split_event θ lo hi T A (fun _=>True)
  have right := split_event θ lo hi T (fun _=>True) B
  simp only [and_true,prob_true,mul_one,←a] at left
  simp only [true_and,prob_true,one_mul,←b] at right
  simpa only [←left,←right,←a,←b] using both

theorem independent_product {K : Type*} [DecidableEq K]
    (θ : I→ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1) (S : Finset K)
    (T : K→Finset I) (E : K→(I→Bit)→Prop) (loc : ∀ k,Depends (T k) (E k))
    (disj : Pairwise fun i j => Disjoint (T i) (T j)) :
    prob (bitPi θ lo hi) (fun x=>∀k∈S,E k x) = ∏k∈S,prob (bitPi θ lo hi) (E k) := by
  induction S using Finset.induction_on with
  | empty => simp [prob_true]
  | insert k S hs ih =>
    simp only [forall_mem_insert,prod_insert hs,←ih]
    apply independent_events _ _ _ _ _ _ (loc k)
    intro x y agree
    have eq (j) (hj : j∈S) := loc j x y (fun i hi=>agree i (mem_sdiff.mpr
      ⟨mem_univ _,fun tok=>disjoint_left.mp (disj (show k≠j from fun a=>hs (a ▸ hj))) tok hi⟩))
    exact ⟨fun h j hj=>(eq j hj).mp (h j hj),fun h j hj=>(eq j hj).mpr (h j hj)⟩

end
end NearlyEven
