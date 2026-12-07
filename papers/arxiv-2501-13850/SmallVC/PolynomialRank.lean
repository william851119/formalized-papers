import SmallVC.PolynomialBlocks
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Finite

namespace SmallVC
open Finset Polynomial
open scoped Classical
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem dimension_difference (d : ℕ) :
    Fintype.card (Low α d) =
        ((univ : Finset (Finset α)).filter (fun S => S.card<d)).card + (Fintype.card α).choose d := by
  let D := (univ : Finset (Finset α)).filter (fun S => S.card≤d)
  have eq : D.filter (fun S => S.card=d) = (univ : Finset α).powersetCard d := by
    ext S
    simp [D,mem_powersetCard]
    omega
  have lt : D.filter (fun S => ¬S.card=d) =
      (univ : Finset (Finset α)).filter (fun S => S.card<d) := by
    ext S
    simp [D]; omega
  have count := card_filter_add_card_filter_not (s:=D) (fun S => S.card=d)
  rw [eq,lt,card_powersetCard,card_univ] at count
  change Fintype.card ↥D = _
  rw [Fintype.card_coe]
  omega

omit [Fintype α] in
private theorem inter_eq_mark {A Y Z : Finset α} {d : ℕ}
    (small : Z.card=d) (a : A.card=d+1) (y : Y.card=d+1) (ne : Y≠A)
    (za : Z⊆A) (zy : Z⊆Y) : A∩Y=Z := by
  have proper : A∩Y≠A := by
    intro eq
    have sub : A⊆Y := eq ▸ inter_subset_right
    exact ne (eq_of_subset_of_card_le sub (by omega)).symm
  have bound := card_lt_card (ssubset_of_subset_of_ne inter_subset_left proper)
  exact (eq_of_subset_of_card_le (subset_inter za zy) (by omega)).symm

/-- Claim 4.3. The three auxiliary-set conditions give one independent
degree-d column per extra set, in addition to the original family. -/
theorem claim_four_three {d s : ℕ} {F : Finset (Finset α)} (uni : Uniform F (d+1))
    (B : Finset α → Finset α) (miss : ∀ A∈F, Missing F A (B A))
    (Y Z : Fin s → Finset α) (good : Admissible (d:=d) F B Y Z) :
    F.card+s ≤ (Fintype.card α).choose d := by
  let L := (univ : Finset (Finset α)).filter (fun S => S.card<d)
  let I := Fin s ⊕ ↥F ⊕ ↥L
  have fex (k : ↥F) := exists_family_column k.val (B k.val) (miss _ k.property).1 (uni _ k.property)
  have hex (H : ↥L) := exists_low_column H.val (mem_filter.mp H.property).2
  let f (k : ↥F) := (fex k).choose
  let h (H : ↥L) := (hex H).choose
  let y (i : Fin s) := -monomial d (Z i)
  let col : I → Coeff α d := Sum.elim y (Sum.elim f h)
  let T (k : ↥F) (i : Fin s) : ℝ :=
    if k.val∩Y i=B k.val then (-1:ℝ)^(k.val\B k.val).card else 0
  let R (k : ↥F) (i : Fin s) := -inc (Z i) k.val
  have evy (i) (X : Finset α) : eval d X (y i) = -inc (Z i) X := by
    change eval d X (-monomial d (Z i))=_
    rw [map_neg,eval_monomial (good.zsize i).le]
  have evf (k : ↥F) (i) : eval d (Y i) (f k) = T k i := by
    have nsub : ¬k.val⊆Y i := fun sub => good.outside i ((eq_of_subset_of_card_le sub
      (by rw [good.size,uni _ k.property])).symm ▸ k.property)
    exact ((fex k).choose_spec (Y i)).trans (by simp [T,inc,nsub])
  have diagf (k u : ↥F) : eval d u.val (f k) = if k=u then -1 else 0 := by
    have absent := (miss _ k.property).2 _ u.property
    have iff : k.val⊆u.val ↔ k=u := ⟨fun sub => Subtype.ext (eq_of_subset_of_card_le sub
      (by rw [uni _ u.property,uni _ k.property])),fun e => e ▸ Subset.rfl⟩
    apply ((fex k).choose_spec u.val).trans
    rw [if_neg absent]
    by_cases e : k=u <;> simp [inc,iff,e]
  have diagy (j i : Fin s) : eval d (Y i) (y j) = if j=i then -1 else 0 := by
    rw [evy]
    by_cases e : j=i
    · subst j; simp [inc,good.sub]
    · have nsub : ¬Z j⊆Y i := by
        intro sub
        have bound := card_le_card (subset_inter (good.sub j) sub)
        rw [good.zsize] at bound
        exact (good.separated j i e).not_ge bound
      simp [inc,e,nsub]
  have clear (i j : Fin s) (ji : j ≤ i) (k : ↥F) : T k i * R k j=0 := by
    by_cases tr : k.val∩Y i=B k.val
    · have nz : ¬Z j⊆k.val := by
        intro incl
        have marked := inter_eq_mark (good.zsize j) (uni _ k.property) (good.size j)
          (fun eq => good.outside j (eq ▸ k.property)) incl (good.sub j)
        rcases lt_or_eq_of_le ji with lt|eq
        · exact good.ordered j i lt _ k.property marked tr
        · subst i
          exact good.newTrace j _ k.property (marked.symm.trans tr)
      simp [R,inc,nz]
    · simp [T,tr]
  have li : LinearIndependent ℝ col := by
    rw [Fintype.linearIndependent_iff]
    intro w relation
    let a (i : Fin s) := w (Sum.inl i)
    let b (k : ↥F) := w (Sum.inr (Sum.inl k))
    let c (H : ↥L) := w (Sum.inr (Sum.inr H))
    have allRows (X : Finset α) :
        (∑ j, a j*eval d X (y j)) + (∑ k, b k*eval d X (f k)) +
          (∑ H, c H * (inc H.val X * ((X.card:ℝ)-d-1))) = 0 := by
      have row := congrArg (eval d X) relation
      simp only [map_zero,map_sum,map_smul,smul_eq_mul] at row
      rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at row
      simpa only [col,Sum.elim_inl,Sum.elim_inr,a,b,c,h,fun H => (hex H).choose_spec X,
        add_assoc] using row
    have lowZero (X : Finset α) (sz : X.card=d+1) :
        (∑ H, c H*(inc H.val X * ((X.card:ℝ)-d-1))) = 0 := by simp [sz]
    have top (i : Fin s) : a i = ∑ k, b k*T k i := by
      have row := allRows (Y i)
      rw [lowZero _ (good.size i),add_zero] at row
      simp only [diagy,evf,mul_ite,mul_neg_one,mul_zero,sum_ite_eq',mem_univ,if_true] at row
      linarith
    have mid (k : ↥F) : b k = ∑ j, a j*R k j := by
      have row := allRows k.val
      rw [lowZero _ (uni _ k.property),add_zero] at row
      simp only [diagf,evy,mul_ite,mul_neg_one,mul_zero,sum_ite_eq',mem_univ,if_true] at row
      dsimp only [R]; linarith
    obtain ⟨ar,br⟩ := block_elimination a b T R top mid clear
    have cr := low_elimination c fun X => by simpa [ar,br] using allRows X
    rintro (i|k|H)
    · exact ar i
    · exact br k
    · exact cr H
  have dim := li.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card,dimension_difference] at dim
  simp only [I,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe] at dim
  dsimp only [L] at dim
  omega

/-- Frankl–Pach with an arbitrary finite ground type, obtained from the
same polynomial argument by taking no auxiliary columns. -/
theorem franklPach {d : ℕ} {F : Finset (Finset α)} (uni : Uniform F (d+1))
    (miss : ∀ A∈F, ∃ B, Missing F A B) : F.card ≤ (Fintype.card α).choose d := by
  let B (A : Finset α) := if h : A∈F then (miss A h).choose else ∅
  have chosen (A) (ha : A∈F) : Missing F A (B A) := by simpa [B,ha] using (miss A ha).choose_spec
  let Y : Fin 0 → Finset α := Fin.elim0
  have ok : Admissible (d:=d) F B Y Y := by constructor <;> intro i <;> exact i.elim0
  simpa using claim_four_three uni B chosen Y Y ok

end
end SmallVC
