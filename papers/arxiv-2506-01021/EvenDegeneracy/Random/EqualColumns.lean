import EvenDegeneracy.Random.Bipartite
import EvenDegeneracy.Random.Mask

namespace EvenDegeneracy.Random.Bipartite
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {n m : ℕ}

theorem prob_row_events {p : ℝ} (hp : 0≤p) (hq : p≤1) (E : Fin n→(Fin m→Bit)→Prop) :
    prob (iidBits p hp hq (Fin n × Fin m)) (fun x=>∀a,E a (fun b=>x (a,b))) =
      ∏a,prob (iidBits p hp hq (Fin m)) (E a) := by
  simp only [prob]
  conv_lhs => rw [←Equiv.sum_comp (Equiv.curry (Fin n) (Fin m) Bit).symm]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  simp only [Fintype.prod_ite_zero,iidBits,Fintype.prod_prod_type]
  congr! 2

theorem equal_coordinates {I : Type*} [Fintype I] [DecidableEq I] {p : ℝ} (hp : 0≤p) (hq : p≤1)
    (i j : I) (distinct : i≠j) :
    prob (iidBits p hp hq I) (fun x=>x i=x j) ≤ 1-pStar p := by
  have same (x : I→Bit) : (∑u∈({i,j}:Finset I),x u)=0 ↔ x i=x j := by
    simp only [sum_pair distinct]
    rcases bit_cases (x i) with h|h <;> rcases bit_cases (x j) with g|g <;>
      simp [h,g,show (1:Bit)+1=0 from rfl]
  have eq := funext (fun x=>propext (same x))
  rw [←eq,parity_mass]
  simp only [card_pair distinct,show character 0=1 from rfl,one_mul]
  by_cases half : p≤1-p
  · rw [pStar,min_eq_left half]
    nlinarith [mul_nonneg hp (sub_nonneg.mpr half)]
  · rw [pStar,min_eq_right (le_of_not_ge half)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr (le_of_not_ge half))]

theorem prob_no_witness {p : ℝ} (hp : 0≤p) (hq : p≤1) (side : Fin n→ℕ) (i : Fin m) :
    prob (iidBits p hp hq _) (fun x : Graph n (m+1)=>¬(witnesses side x i).Nonempty) ≤
      (1-pStar p)^(univ.filter (fun a=>side a=i.val%2)).card := by
  let E (a : Fin n) (row : Fin (m+1)→Bit) := side a=i.val%2 → row i.castSucc=row i.succ
  have eq : (fun x : Graph n (m+1)=>¬(witnesses side x i).Nonempty) =
      fun x=>∀a,E a (fun b=>x (a,b)) := by
    funext x
    simp [witnesses,E,Finset.Nonempty]
  rw [eq,prob_row_events hp hq E]
  have bounds (a : Fin n) : prob (iidBits p hp hq _) (E a) ≤ if side a=i.val%2 then 1-pStar p else 1 := by
    by_cases onSide : side a=i.val%2
    · simp only [E,onSide,true_implies,if_true]
      exact equal_coordinates hp hq _ _ (by simp [Fin.ext_iff])
    · rw [if_neg onSide]
      exact prob_le_one ..
  refine (prod_le_prod (fun _ _=>prob_nonneg ..) (fun a _=>bounds a)).trans_eq ?_
  rw [←prod_filter]
  simp

def twoColumns (n : ℕ) (i : Fin m) : Finset (Fin n × Fin (m+1)) :=
  univ ×ˢ {i.castSucc,i.succ}

theorem remaining_layered (n : ℕ) (i : Fin m) :
    Layered ((m+1-2:ℕ):ℝ) (fun a : Fin n=>rowSet (m+1) a \ twoColumns n i) := by
  apply disjoint_layered
  · intro a b diff
    rw [disjoint_left]
    rintro ⟨v,c⟩ ha hb
    have ha' := (mem_sdiff.mp ha).1
    have hb' := (mem_sdiff.mp hb).1
    simp only [rowSet,mem_product,mem_singleton,mem_univ,and_true] at ha' hb'
    exact diff (ha'.symm.trans hb')
  · intro a
    have eq : rowSet (m+1) a \ twoColumns n i = ({a} : Finset (Fin n)) ×ˢ (univ \ {i.castSucc,i.succ}) := by
      ext ⟨v,b⟩
      simp [rowSet,twoColumns,and_comm]
    rw [eq]
    simp [card_sdiff_of_subset,show i.castSucc≠i.succ from (by simp [Fin.ext_iff])]

end
end EvenDegeneracy.Random.Bipartite
