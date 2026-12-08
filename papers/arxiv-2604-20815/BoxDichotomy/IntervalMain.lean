import BoxDichotomy.IntervalInduction

namespace BoxDichotomy.Intervals.System
open Finset
open scoped Classical
noncomputable section
universe u v
variable {P : Type u} [Fintype P] {V : P→Type v} [∀i,Fintype (V i)]

private theorem singleton_bound (A : System P V) (l : P) [Subsingleton P] {t : ℕ}
    (free : A.free t) : A.number < t := by
  classical
  letI : DecidableEq P := fun _ _=>Classical.propDecidable _
  have small : Fintype.card (V l)<t := by
    by_contra! many
    have sets (i : P) : ∃S : Finset (V i),S.card=t := by
      obtain rfl := Subsingleton.elim i l
      obtain ⟨S,_,eq⟩ := exists_subset_card_eq (by simpa only [card_univ] using many : t≤(univ:Finset (V i)).card)
      exact ⟨S,eq⟩
    choose S sc using sets
    apply free
    refine ⟨S,sc,fun w _=>⟨A.lo l (w l),?_⟩⟩
    intro i
    obtain rfl := Subsingleton.elim i l
    exact ⟨le_rfl,A.valid ..⟩
  have inj : Function.Injective (fun w : A.Choice=>w.val l) := by
    intro a b eq
    apply Subtype.ext
    funext i
    obtain rfl := Subsingleton.elim i l
    exact eq
  unfold number
  apply lt_of_le_of_lt _ small
  exact @Fintype.card_le_of_injective A.Choice (V l) _ _ _ inj

theorem positive_bound (A : System P V) (pt : Nonempty P) {t : ℕ}
    (ht : 0<t) (pos : ∀i,0<Fintype.card (V i)) (free : A.free t) :
    A.number<4^(Fintype.card P-1)*g t (fun i=>Fintype.card (V i)) := by
  classical
  suffices main : ∀r (I : Type u) [Fintype I] [Nonempty I] (W : I→Type v) [∀i,Fintype (W i)],
      Fintype.card I=r → ∀ C : System I W,(∀i,0<Fintype.card (W i))→C.free t→
        C.number<4^(r-1)*g t (fun i=>Fintype.card (W i)) by
    exact main _ P V rfl A pos free
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro I _ _ W _ size C positive avoid
    let l := Classical.arbitrary I
    cases subsingleton_or_nontrivial I with
    | inl one =>
      have size1 : Fintype.card I=1 := Fintype.card_eq_one_iff.mpr ⟨l,fun i=>Subsingleton.elim i l⟩
      have er (i : I) : (∏ j∈univ.erase i,Fintype.card (W j))=1 := by
        apply Finset.prod_eq_one
        intro j hj
        exact False.elim ((mem_erase.mp hj).1 (Subsingleton.elim j i))
      rw [←size,size1]
      simp only [Nat.sub_self,pow_zero,one_mul,g]
      have eg : (∑i, ∏ j∈univ.erase i,Fintype.card (W j))=1 := by simp only [er,sum_const,card_univ,size1,one_smul]
      convert singleton_bound C l avoid using 1
      calc t*_ = t*1 := by
             apply congrArg (t*·)
             convert eg using 1
             congr!
           _ = t := Nat.mul_one _
    | inr nt =>
      let O := {i : I // i≠l}
      have cardO : Fintype.card O+1=r := by
        have eq := Fintype.card_congr (Equiv.sumCompl (·=l))
        simpa only [Fintype.card_sum,Fintype.card_unique,add_comm,size,O] using eq
      letI : Nonempty O := by obtain ⟨j,ne⟩:=exists_ne l; exact ⟨⟨j,ne⟩⟩
      let k := Fintype.card O
      let z (i : O) := Fintype.card (W i.val)
      let K := 4^(k-1)*g t z
      have pk : 0<k := Fintype.card_pos
      have pK : 0<K := Nat.mul_pos (Nat.pow_pos (by decide)) (g_pos z (fun i=>positive i.val) ht)
      have before (S : ∀i:O,Finset (W i.val)) (alive : ∀i,0<(S i).card) (no : ((C.away l).restrict S).free t) :
          ((C.away l).restrict S).number<K := by
        let prior := ih k (by dsimp [k]; omega) O (fun i=>↥(S i)) rfl ((C.away l).restrict S)
          (fun i=>by simpa only [Fintype.card_coe] using alive i) no
        simp only [Fintype.card_coe] at prior
        exact prior.trans_le (Nat.mul_le_mul_left _ (g_subsets S t))
      have no := C.partial_free l pK avoid before
      have pair := propositionA_2 (C.away l).bot (C.away l).top (C.lo l) (C.hi l)
        (C.away l).validIntersection (C.valid l) pK ht (Nat.add_pos_right _ (positive l)) no
      have volume : Fintype.card (C.away l).Choice ≤ ∏i:O,z i := by
        simpa only [Fintype.card_pi] using Fintype.card_le_of_injective (fun w : (C.away l).Choice=>w.val) Subtype.val_injective
      have exponent : r-1=k-1+1 := by dsimp [k] at *; omega
      have factor : 1≤4^(k-1) := Nat.one_le_pow _ _ (by decide)
      rw [C.number_adjacent l]
      apply pair.trans_le
      rw [g_split t l,exponent,pow_succ]
      dsimp only [K]
      calc _ ≤4*((∏i:O,z i)*t+Fintype.card (W l)*(4^(k-1)*g t z)) :=
             Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ volume) _)
           _ ≤ _ := by
             change _ ≤ _*(Fintype.card (W l)*g t z+t*∏i:O,z i)
             nlinarith only [Nat.mul_le_mul_right (4*t*∏i:O,z i) factor]
end
end BoxDichotomy.Intervals.System
