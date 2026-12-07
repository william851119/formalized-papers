import Oddtown.RepeatedColumns
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Oddtown
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
/-- Bounding the union of component families while retaining the overlap
of two of them. This is the first case of Lemma 3.4. -/
theorem count_overlap {ι : Type*} [DecidableEq ι] (T : Finset ι) (P : ι→Finset (Finset α))
    {i j : ι} (hi : i∈T) (hj : j∈T) (ne : i≠j) {n : ℕ} (cap : ∀ k∈T, (P k).card≤n) :
    (T.biUnion P).card + (P i∩P j).card ≤ T.card*n := by
  let R := (T.erase i).biUnion P
  have split : T.biUnion P = P i∪R := by rw [←biUnion_insert,insert_erase hi]
  have overlap : P i∩P j ⊆ P i∩R := by
    intro X hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).1,
      mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨ne.symm,hj⟩,(mem_inter.mp hx).2⟩⟩
  have rest : R.card ≤ (T.erase i).card*n := by
    calc R.card ≤ ∑ k∈T.erase i,(P k).card := card_biUnion_le
         _ ≤ ∑ _∈T.erase i,n := sum_le_sum (fun k hk => cap k (mem_erase.mp hk).2)
         _ = _ := by simp
  rw [split]
  calc _ ≤ (P i∪R).card+(P i∩R).card := Nat.add_le_add_left (card_le_card overlap) _
       _ = _ := card_union_add_card_inter (P i) R
       _ ≤ n+(T.erase i).card*n := Nat.add_le_add (cap i hi) rest
       _ = _ := by
         rw [Nat.add_comm n,←Nat.succ_mul]
         exact congrArg (·*n) (card_erase_add_one hi)

omit [Fintype α] in
/-- Restrict all members of an Oddtown to a ground set that already
contains them. The transport preserves intersections and family size. -/
theorem supported_count {F : Finset (Finset α)} {ℓ : ℕ} (odd : IsOddtown ℓ F)
    (U : Finset α) (sub : ∀ A∈F, A⊆U)
    (cap : ∀ G : Finset (Finset ↥U), IsOddtown ℓ G → G.card≤ℓ.primeFactors.card*U.card) :
    F.card≤ℓ.primeFactors.card*U.card := by
  let f (A : Finset α) := A.subtype (·∈U)
  have size {A : Finset α} (h : A⊆U) : (f A).card=A.card := by
    rw [show f A=A.subtype (·∈U) from rfl,card_subtype,filter_eq_self.mpr h]
  have inj : Set.InjOn f (F : Set _) := by
    intro A ha B hb eq
    ext x
    by_cases hx : x∈U
    · exact (mem_subtype (p:= (·∈U)) (a:=⟨x,hx⟩)).symm.trans
        ((Finset.ext_iff.mp eq ⟨x,hx⟩).trans mem_subtype)
    · exact iff_of_false (fun h => hx (sub A ha h)) (fun h => hx (sub B hb h))
  have valid : IsOddtown ℓ (F.image f) := by
    constructor
    · intro Y hy
      obtain ⟨A,ha,rfl⟩ := mem_image.mp hy
      rw [size (sub A ha)]
      exact odd.1 A ha
    · intro Y hy Z hz ne
      obtain ⟨A,ha,rfl⟩ := mem_image.mp hy
      obtain ⟨B,hb,rfl⟩ := mem_image.mp hz
      have eq : f A∩f B=f (A∩B) := by ext x; simp [f]
      rw [eq,size (inter_subset_left.trans (sub A ha))]
      exact odd.2 A ha B hb (fun h => ne (congrArg f h))
  simpa only [card_image_of_injOn inj] using cap (F.image f) valid

/-- The second case of Lemma 3.4. The two small numbers of distinct
columns force a common class of size at least n^(1/5). Delete the
largest multiple of ℓ in the class before applying the trivial cap. -/
theorem bad_column_union {n ℓ : ℕ} (hn : 0<n) (pos : 0<ℓ)
    {H K : Finset (Finset (Fin n))} (odd : IsOddtown ℓ (H∪K))
    (h : (columnCount H:ℝ)≤(n:ℝ)^(2/5:ℝ)) (k : (columnCount K:ℝ)≤(n:ℝ)^(2/5:ℝ))
    (cap : ∀ (U : Finset (Fin n)) (G : Finset (Finset ↥U)), IsOddtown ℓ G →
      G.card≤ℓ.primeFactors.card*U.card) :
    ((H∪K).card:ℝ) ≤ ℓ.primeFactors.card*((n:ℝ)-(n:ℝ)^(1/5:ℝ)+ℓ) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨S,count,same⟩ := common_columns H K
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have cover : (n:ℝ)≤(columnCount H:ℝ)*columnCount K*S.card := by
    exact_mod_cast (show n≤columnCount H*columnCount K*S.card by simpa using count)
  have volume : (n:ℝ) ≤ (n:ℝ)^(4/5:ℝ)*S.card := by
    refine cover.trans ?_
    rw [show (4/5:ℝ)=2/5+2/5 by norm_num,Real.rpow_add np]
    gcongr
  have scale : (n:ℝ)^(1/5:ℝ)≤S.card := by
    apply le_of_mul_le_mul_left (a:=(n:ℝ)^(4/5:ℝ)) _ (Real.rpow_pos_of_pos np _)
    rwa [←Real.rpow_add np,show (4/5:ℝ)+1/5=1 by norm_num,Real.rpow_one]
  let m := ℓ*(S.card/ℓ)
  have small : m≤S.card := Nat.mul_div_le _ _
  obtain ⟨D,ds,dc⟩ := exists_subset_card_eq small
  obtain ⟨valid,size,inside⟩ := erase_columns odd (show ℓ∣D.card from dc ▸ dvd_mul_right ..)
    (fun X hx => (same X hx).imp (ds.trans ·) (fun dis => dis.mono_left ds))
  have total := supported_count valid Dᶜ inside (cap Dᶜ)
  rw [size,card_compl,Fintype.card_fin,dc] at total
  have mn : m≤n := small.trans (S.card_le_univ.trans_eq (Fintype.card_fin _))
  have realTotal : ((H∪K).card:ℝ) ≤ ℓ.primeFactors.card*((n:ℝ)-m) := by
    rw [←Nat.cast_sub mn]
    exact_mod_cast total
  have div := Nat.mod_add_div S.card ℓ
  have rem := Nat.mod_lt S.card pos
  have close : S.card≤m+ℓ := by dsimp [m]; omega
  have closeR : (S.card:ℝ)≤(m:ℝ)+ℓ := by exact_mod_cast close
  exact realTotal.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end
end Oddtown
