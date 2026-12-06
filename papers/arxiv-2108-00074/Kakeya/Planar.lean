import Kakeya.Lines
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! The planar incidence argument in §4. -/

namespace Kakeya
open Finset
noncomputable section
variable {F : Type*} [Field F] [Fintype F]

private def planeGraph (s c : F) : Finset (Fin 2 → F) :=
  Finset.univ.map ⟨fun x ↦ ![x,c+x*s], fun _ _ h ↦ congrFun h 0⟩

private theorem planeGraph_inter [DecidableEq F] (s t a b : F) (hne : s ≠ t) :
    ((planeGraph s a) ∩ (planeGraph t b)).card ≤ 1 := by
  classical
  apply Finset.card_le_one_iff.mpr
  intro p q hp hq
  obtain ⟨⟨x,_,rfl⟩,⟨y,_,hy⟩⟩ := (and_congr Finset.mem_map Finset.mem_map).mp (Finset.mem_inter.mp hp)
  obtain ⟨⟨z,_,rfl⟩,⟨w,_,hw⟩⟩ := (and_congr Finset.mem_map Finset.mem_map).mp (Finset.mem_inter.mp hq)
  have hxy : y=x := congrFun hy 0
  have hwz : w=z := congrFun hw 0
  subst y w
  have h₁ : b+x*t=a+x*s := congrFun hy 1
  have h₂ : b+z*t=a+z*s := congrFun hw 1
  have hprod : (x-z)*(s-t)=0 := by linear_combination h₂ - h₁
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hne))
  subst z
  rfl

/-- For q distinct finite slopes, any two of the chosen lines share at most
one point. Inserting lines successively bounds the total overcount. -/
theorem planar_lower (K : Finset (Fin 2 → F)) (hK : IsAlmostKakeya (F:=F) (n:=1) K) :
    Fintype.card F * (Fintype.card F+1) ≤ 2*K.card := by
  classical
  choose origin horigin using hK
  let c : F → F := fun s ↦ origin (fun _ ↦ s) 1 - origin (fun _ ↦ s) 0*s
  let L := fun s : F ↦ planeGraph s (c s)
  have subset (s : F) : L s ⊆ K := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hp
    have h := horigin (fun _ ↦ s) (x - origin (fun _ ↦ s) 0)
    convert h using 1
    funext i
    fin_cases i <;> simp [linePoint, c]
    ring
  have H (S : Finset F) : 2*S.card*Fintype.card F ≤
      2*(S.biUnion L).card + S.card*(S.card-1) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert s S hs ih =>
      have inter : (L s ∩ S.biUnion L).card ≤ S.card := by
        have eq : L s ∩ S.biUnion L = S.biUnion fun t ↦ L s ∩ L t := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_biUnion]
          grind
        rw [eq]
        exact (Finset.card_biUnion_le).trans (by
          calc
            ∑ t ∈ S, (L s ∩ L t).card ≤ ∑ _ ∈ S, 1 := Finset.sum_le_sum fun t ht ↦
              planeGraph_inter s t (c s) (c t) (fun he ↦ hs (he.symm ▸ ht))
            _ = S.card := by simp)
      have hu := Finset.card_union_add_card_inter (L s) (S.biUnion L)
      have size : (L s).card = Fintype.card F := by simp [L,planeGraph]
      rw [size] at hu
      rw [Finset.card_insert_of_notMem hs,Finset.biUnion_insert, Nat.add_sub_cancel]
      cases hc : S.card with
      | zero => simp_all
      | succ k =>
        rw [hc, Nat.succ_sub_one] at ih
        rw [hc] at inter
        nlinarith
  have sub : Finset.univ.biUnion L ⊆ K := Finset.biUnion_subset.mpr fun s _ ↦ subset s
  have hb := H Finset.univ
  have hu := Finset.card_le_card sub
  rw [Finset.card_univ] at hb
  obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α:=F))
  rw [hq, Nat.succ_sub_one] at hb
  rw [hq]
  nlinarith

end
end Kakeya
