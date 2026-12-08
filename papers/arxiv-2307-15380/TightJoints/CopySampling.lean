import TightJoints.VarietyMultiplicity
import Mathlib.Logic.Equiv.Prod

namespace TightJoints.Multiplicity.Copies
open Finset Real
open scoped Classical
noncomputable section
variable {L : Type*} [Fintype L] (a : L→ℕ)
abbrev Label := (l : L) × Fin (a l)
abbrev Sample := (l : L) → Fin (a l)
def select (f : Sample a) : L ↪ Label a :=
  ⟨fun l=>⟨l,f l⟩,fun _ _ h=>congrArg Sigma.fst h⟩

omit [Fintype L] in
theorem select_mem (e : Finset L) (f : Sample a) (l : L) (j : Fin (a l)) :
    (⟨l,j⟩ : Label a)∈e.map (select a f) ↔ l∈e ∧ f l=j := by
  constructor
  · rintro h
    obtain ⟨b,hb,eq⟩ := mem_map.mp h
    obtain rfl : b=l := congrArg Sigma.fst eq
    exact ⟨hb,by simpa [select] using eq⟩
  · rintro ⟨hl,rfl⟩
    exact mem_map_of_mem _ hl

private def assignment {e : Finset L} {G : Finset (Finset (Label a))}
    (edge : ∀ f,e.map (select a f)∈G) (f : Sample a) : G := ⟨_,edge f⟩

private def distribution {e : Finset L} {G : Finset (Finset (Label a))}
    (edge : ∀ f,e.map (select a f)∈G) (E : G) : ℝ :=
  ∑ f : Sample a,if assignment a edge f=E then (Fintype.card (Sample a):ℝ)⁻¹ else 0

private theorem probability (positive : ∀l,0<a l) {e : Finset L} {G : Finset (Finset (Label a))}
    (edge : ∀ f,e.map (select a f)∈G) : distribution a edge∈stdSimplex ℝ G := by
  haveI : Nonempty (Sample a) := ⟨fun l=>⟨0,positive l⟩⟩
  constructor
  · intro E
    exact sum_nonneg fun _ _=>by split <;> positivity
  · simp only [distribution,sum_comm (s:=univ) (t:=univ) (f:=fun E f=>
        if assignment a edge f=E then (Fintype.card (Sample a):ℝ)⁻¹ else 0)]
    have hz : (∏ i,(a i:ℝ)) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun i _=>Nat.cast_ne_zero.mpr (positive i).ne')
    simp [hz]

private theorem frequency (positive : ∀l,0<a l) (l : L) (j : Fin (a l)) :
    (∑ f : Sample a,if f l=j then (Fintype.card (Sample a):ℝ)⁻¹ else 0)=(a l:ℝ)⁻¹ := by
  classical
  let B := (b : {b : L // b≠l})→Fin (a b.val)
  haveI : Nonempty B := ⟨fun b=>⟨0,positive b.val⟩⟩
  let split := Equiv.piSplitAt l (fun b=>Fin (a b))
  have count : (Fintype.card (Sample a):ℝ)=(a l:ℝ)*(Fintype.card B:ℝ) := by
    exact_mod_cast (Fintype.card_congr split).trans (by simp [B])
  have reindex := split.sum_comp (fun p : Fin (a l) × B=>
    if p.1=j then (Fintype.card (Sample a):ℝ)⁻¹ else 0)
  change (∑ f : Sample a,if (split f).1=j then _ else _) = _
  rw [reindex,Fintype.sum_prod_type]
  rw [count]
  have Bpos : (Fintype.card B:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change (∑ x : Fin (a l),∑ _ : B,if x=j then ((a l:ℝ)*Fintype.card B)⁻¹ else 0)=_
  simp only [sum_ite_irrel,sum_const,card_univ,nsmul_eq_mul,mul_zero,
    sum_ite_eq',mem_univ,if_true,mul_inv_rev,←mul_assoc,mul_inv_cancel₀ Bpos,one_mul]

private theorem clone_marginal (positive : ∀l,0<a l) {e : Finset L} {G : Finset (Finset (Label a))}
    (edge : ∀ f,e.map (select a f)∈G) (l : L) (j : Fin (a l)) :
    marginal G (distribution a edge) ⟨l,j⟩=if l∈e then (a l:ℝ)⁻¹ else 0 := by
  let p (f : Sample a) := (Fintype.card (Sample a):ℝ)⁻¹
  have swap : marginal G (distribution a edge) ⟨l,j⟩ =
      ∑ f : Sample a,if (⟨l,j⟩ : Label a)∈(assignment a edge f).val then p f else 0 := by
    let z : Label a := ⟨l,j⟩
    calc
      _ = ∑ E : G,∑ f : Sample a,if assignment a edge f=E then
            (if z∈E.val then p f else 0) else 0 := by
        unfold marginal distribution
        apply sum_congr rfl
        intro E _
        by_cases h : (⟨l,j⟩ : Label a)∈E.val <;> simp [z,h,p]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro f _
        simp [z]
  rw [swap]
  simp only [assignment,select_mem]
  by_cases hl : l∈e
  · simpa [hl,p] using frequency a positive l j
  · simp [hl]

/-- One independently and uniformly sampled copy for each selected variety
contributes the product of the copy counts to the s-th power of ν*. -/
theorem product_le (positive : ∀l,0<a l) {e : Finset L} {G : Finset (Finset (Label a))}
    [Nonempty G] (edge : ∀ f,e.map (select a f)∈G) (s : ℕ) :
    (∏ l∈e,(a l:ℝ))^((s:ℝ)⁻¹) ≤ entropyMultiplicity G s := by
  have ent (l) : ∑ j : Fin (a l),negMulLog (marginal G (distribution a edge) ⟨l,j⟩)=
      if l∈e then log (a l) else 0 := by
    simp only [clone_marginal a positive edge]
    by_cases hl : l∈e
    · simp [hl,negMulLog_def,log_inv,(positive l).ne']
    · simp [hl]
  have equal : value G s (distribution a edge)=(∏ l∈e,(a l:ℝ))^((s:ℝ)⁻¹) := by
    rw [value,Fintype.sum_sigma]
    simp only [ent,←sum_filter,filter_mem_eq_inter,univ_inter]
    rw [Real.rpow_def_of_pos (prod_pos fun l _=>Nat.cast_pos.mpr (positive l)),
      Real.log_prod (fun l _=>Nat.cast_ne_zero.mpr (positive l).ne'),div_eq_mul_inv]
  exact equal ▸ value_le G s (probability a positive edge)

end
end TightJoints.Multiplicity.Copies
