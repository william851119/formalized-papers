import EdgeInducibility.LinkTriangles
import EdgeInducibility.IteratedBound

namespace EdgeInducibility.LocalGraph
open Filter Finset
open scoped Classical
noncomputable section

def linkFamilies (n : ℕ) : Finset (Finset (Finset (Fin n))) :=
  univ.filter (fun F=>(∀S∈F,S.card=3) ∧ BipartiteLinks F)

def linkExtremum (n : ℕ) : ℕ := (linkFamilies n).sup Finset.card

theorem linkExtremum_eq (n : ℕ) : linkExtremum n=cycleThree.extremum n false := by
  apply le_antisymm
  · apply Finset.sup_le
    intro F h
    obtain ⟨H,sub⟩ := link_family_embeds F (mem_filter.mp h).2.1 (mem_filter.mp h).2.2
    exact (card_le_card sub).trans (cycleThree.count_le_extremum false H (by simp))
  · obtain ⟨H,_,eq⟩ := cycleThree.extremum_attained n false
    rw [←eq]
    refine le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_univ _,?_,cycleThree_links H⟩)
    intro S h
    obtain ⟨e⟩ := mem_copySets.mp h
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_congr e.vertex.symm

theorem cycleThree_lower : (1:ℝ)/4≤cycleThree.inducibility false := by
  have recurrence (n : ℕ) : 1*n^(Fintype.card (Fin 3))+3*cycleThree.extremum n false≤cycleThree.extremum (3*n) false := by
    obtain ⟨H,_,eq⟩ := cycleThree.extremum_attained n false
    let σ (_ : Fin 3×Fin n) := Equiv.refl Bool
    have step := (lex_copies cycleThree H σ (by decide)).trans (cycleThree.count_le_extremum_card false _ (by simp))
    simpa only [Fintype.card_prod,Fintype.card_fin,eq,one_mul] using step
  have h := cycleThree.template_density false 3 1 (by decide) (by norm_num) recurrence
  norm_num at h ⊢
  linarith

/-- The o(1) upper bound in Conjecture 6.1, stated with its usual epsilon
quantifier. No truth value is assumed for the conjecture. -/
def erdosSos : Prop := ∀ε : ℝ,0<ε→∀ᶠ n : ℕ in atTop,∀ F∈linkFamilies n,
  (F.card:ℝ)≤(1/4+ε)*(n.choose 3:ℝ)

theorem erdosSos_iff : erdosSos ↔ cycleThree.inducibility false=1/4 := by
  let d (n : ℕ) := (cycleThree.extremum n false:ℝ)/(n.choose 3:ℝ)
  have upper : IsBoundedUnder (·≤·) atTop d := isBoundedUnder_of_eventually_le (a:=1)
    (Eventually.of_forall fun n=>div_le_one_of_le₀ (by exact_mod_cast (by
      simpa using cycleThree.extremum_le_choose n false : cycleThree.extremum n false≤n.choose 3)) (Nat.cast_nonneg _))
  have co : IsCoboundedUnder (·≤·) atTop d := isCoboundedUnder_le_of_eventually_le atTop
    (Eventually.of_forall fun n=>show 0≤d n by dsimp [d]; positivity)
  have val : limsup d atTop=cycleThree.inducibility false := by simp only [d,inducibility,Fintype.card_fin]
  constructor
  · intro h
    refine le_antisymm ?_ cycleThree_lower
    rw [←val]
    apply le_of_forall_pos_le_add
    intro ε he
    apply limsup_le_of_le co
    filter_upwards [h ε he,eventually_ge_atTop (3:ℕ)] with n bound hn
    obtain ⟨H,_,eq⟩ := cycleThree.extremum_attained n false
    have F : cycleThree.copySets H∈linkFamilies n := mem_filter.mpr ⟨mem_univ _,by
      intro S hs
      obtain ⟨e⟩ := mem_copySets.mp hs
      simpa using Fintype.card_congr e.vertex.symm,cycleThree_links H⟩
    have e := bound _ F
    exact (div_le_iff₀ (by exact_mod_cast Nat.choose_pos hn)).mpr (eq ▸ e)
  · intro eq ε he
    have lt : limsup d atTop<1/4+ε := by rw [val,eq]; linarith
    filter_upwards [eventually_lt_of_limsup_lt lt upper,eventually_ge_atTop (3:ℕ)] with n hi hn
    intro F hF
    have size : F.card≤cycleThree.extremum n false := linkExtremum_eq n ▸ (le_sup (f:=card) hF)
    exact (show (F.card:ℝ)≤cycleThree.extremum n false by exact_mod_cast size).trans
      ((div_le_iff₀ (by exact_mod_cast Nat.choose_pos hn)).mp hi.le)

end
end EdgeInducibility.LocalGraph
