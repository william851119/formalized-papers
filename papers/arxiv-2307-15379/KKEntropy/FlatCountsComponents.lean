import KKEntropy.FlatCountsAllocation
import KKEntropy.FlatCountsNormalized

namespace KKEntropy.Questions.FlatCounts
open Finset Function
open scoped Classical
noncomputable section
variable {P L : Type*} [Fintype P] [DecidableEq P] [DecidableEq L] (pick : P→Fin 3→L)

def used (S : Finset P) : Finset L := S.biUnion fun p => univ.image (pick p)

omit [Fintype P] [DecidableEq P] in
theorem mem_used {S : Finset P} {l : L} : l∈used pick S ↔ ∃p∈S,∃i,pick p i=l := by
  simp [used]

omit [Fintype P] [DecidableEq P] in
theorem used_mono : Monotone (used pick) := by
  intro S T sub l hl
  obtain ⟨p,hp,i,eq⟩ := (mem_used pick).mp hl
  exact (mem_used pick).mpr ⟨p,sub hp,i,eq⟩

omit [Fintype P] in
theorem used_union (A B : Finset P) : used pick (A∪B)=used pick A∪used pick B :=
  union_biUnion ..

def restrictedPick (S : Finset P) (p : S) := pick p.val

omit [Fintype P] [DecidableEq P] in
theorem used_on (S : Finset P) : used (restrictedPick pick S) univ=used pick S := by
  ext l; simp [mem_used,restrictedPick]

theorem split_counts {C A x y s t : ℝ} (c : 0≤C) (a : 0≤A)
    (hx : 0≤x) (hy : 0≤y) (hs : 0≤s) (ht : 0≤t)
    (one : x^2≤C*A*s^2) (two : y^2≤C*A*t^2) :
    (x+y)^2≤C*A*(s+t)^2 := by
  have ca := mul_nonneg c a
  have root (z b : ℝ) (hz : 0≤z) (hb : 0≤b) (bound : z^2≤C*A*b^2) :
      z≤Real.sqrt (C*A)*b := by
    apply (sq_le_sq₀ hz (mul_nonneg (Real.sqrt_nonneg _) hb)).mp
    rwa [mul_pow,Real.sq_sqrt ca]
  have both := add_le_add (root _ _ hx hs one) (root _ _ hy ht two)
  rw [←mul_add] at both
  simpa only [mul_pow,Real.sq_sqrt ca] using pow_le_pow_left₀ (add_nonneg hx hy) both 2

omit [Fintype P] in
/-- A bound with two weighted flat classes passes from connected
configurations to arbitrary configurations. Only the flats selected by
points of a component are counted. The two classes may coincide. -/
theorem of_connected (G H : Finset L) {C : ℝ} (nonneg : 0≤C)
    (bound : ∀ S : Finset P, Connected (restrictedPick pick S) →
      (S.card:ℝ)^2 ≤ C*((used pick S∩G).card:ℝ)*((used pick S∩H).card:ℝ)^2)
    (S : Finset P) :
    (S.card:ℝ)^2 ≤ C*((used pick S∩G).card:ℝ)*((used pick S∩H).card:ℝ)^2 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases conn : Connected (restrictedPick pick S)
    · exact bound S conn
    unfold Connected at conn
    push Not at conn
    obtain ⟨T,has,proper,cut⟩ := conn
    let A := T.image Subtype.val
    let B := S\A
    have sub : A⊆S := by rintro _ h; obtain ⟨t,_,rfl⟩ := mem_image.mp h; exact t.property
    have neq : A≠S := by
      intro eq
      apply proper
      apply eq_univ_of_forall
      intro p
      have incl : S⊆A := eq.ge
      obtain ⟨q,hq,id⟩ := mem_image.mp (incl p.property)
      exact Subtype.ext id ▸ hq
    have smallerA : A⊂S := Finset.ssubset_iff_subset_ne.mpr ⟨sub,neq⟩
    have smallerB : B⊂S := by
      apply Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,?_⟩
      obtain ⟨t,ht⟩ := has
      intro eq
      have incl : S⊆B := eq.ge
      have bad : t.val∈B := incl t.property
      exact (mem_sdiff.mp bad).2 (mem_image_of_mem _ ht)
    have unionAB : A∪B=S := union_sdiff_of_subset sub
    have dis : Disjoint (used pick A) (used pick B) := by
      apply disjoint_left.mpr
      intro l hl hr
      obtain ⟨p,hp,i,pi⟩ := (mem_used pick).mp hl
      obtain ⟨q,hq,j,qj⟩ := (mem_used pick).mp hr
      obtain ⟨p',hp',rfl⟩ := mem_image.mp hp
      let q' : S := ⟨q,(mem_sdiff.mp hq).1⟩
      have out : q'∉T := fun h => (mem_sdiff.mp hq).2 (mem_image_of_mem _ h)
      exact cut p' hp' q' out i j (pi.trans qj.symm)
    let scale := (C*((used pick S∩G).card:ℝ))
    have lift (U : Finset P) (lt : U⊂S) : (U.card:ℝ)^2 ≤ scale*((used pick U∩H).card:ℝ)^2 := by
      apply (ih U lt).trans
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_left _ nonneg
      exact Nat.cast_le.mpr (card_le_card (fun l hl => mem_inter.mpr
        ⟨used_mono pick lt.1 (mem_inter.mp hl).1,(mem_inter.mp hl).2⟩))
    have combined := split_counts nonneg (Nat.cast_nonneg (α:=ℝ) (used pick S∩G).card)
      (Nat.cast_nonneg (α:=ℝ) A.card) (Nat.cast_nonneg (α:=ℝ) B.card)
      (Nat.cast_nonneg (α:=ℝ) (used pick A∩H).card) (Nat.cast_nonneg (α:=ℝ) (used pick B∩H).card) (lift A smallerA) (lift B smallerB)
    have abSize : A.card+B.card=S.card := by
      rw [←unionAB,card_union_of_disjoint]
      exact disjoint_sdiff
    have faces : (used pick A∩H).card+(used pick B∩H).card=(used pick S∩H).card := by
      rw [←unionAB,used_union,union_inter_distrib_right,card_union_of_disjoint]
      exact dis.mono inter_subset_left inter_subset_left
    simpa only [←Nat.cast_add,abSize,faces] using combined

end
end KKEntropy.Questions.FlatCounts
