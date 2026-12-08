import TightJoints.CriticalBalancing

namespace TightJoints.Capped
open Finset KKEntropy.Joints
open scoped Classical
noncomputable section
variable {P L : Type*} [Fintype P] [Fintype L]
variable (N : L → Finset P) (δ : L → ℕ)

/-- Restriction to a subset of marked points caps each curve's degree
by its number of remaining incidences. -/
def fee (T : Finset P) (l : L) : ℝ := (min (δ l) ((N l)∩T).card : ℕ)
def cost (T : Finset P) : ℝ := ∑ l,fee N δ T l
def weight (l : L) : ℝ := ((N l).card:ℝ) - fee N δ univ l

omit [Fintype P] [Fintype L] in
theorem fee_le (T : Finset P) (l : L) : fee N δ T l ≤ ((N l)∩T).card :=
  Nat.cast_le.mpr (min_le_right ..)

omit [Fintype L] in
theorem weight_nonneg (l : L) : 0≤weight N δ l := by
  simpa only [weight,sub_nonneg,inter_univ] using fee_le N δ univ l

variable {d : ℕ}

theorem total [Nonempty P] (inc : ∀ T : Finset P, (∑ l,((N l)∩T).card)=d*T.card) :
    (∑ l,weight N δ l) = ((d:ℝ)-cost N δ univ/(Fintype.card P:ℝ))*Fintype.card P := by
  have card := (Nat.cast_inj (R:=ℝ)).mpr (inc univ)
  simp only [inter_univ,Nat.cast_sum,Nat.cast_mul,card_univ] at card
  have nz : (Fintype.card P:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [weight,sum_sub_distrib,cost,sub_mul,div_mul_cancel₀ _ nz,card]

/-- Minimizing cost per point and then minimizing the number of points
gives a restriction with strictly higher cost per point on every proper
nonempty subfamily. -/
theorem minimum [Nonempty P] :
    ∃ S : Finset P, S.Nonempty ∧ cost N δ S/S.card ≤ cost N δ univ/(Fintype.card P:ℝ) ∧
      ∀ T ⊂ S, T.Nonempty → cost N δ S/S.card < cost N δ T/T.card := by
  let pool := (univ : Finset (Finset P)).filter Finset.Nonempty
  let rate (T : Finset P) := cost N δ T/T.card
  have full : (univ : Finset P)∈pool := mem_filter.mpr ⟨mem_univ _,univ_nonempty⟩
  obtain ⟨M,hM,least⟩ := exists_min_image pool rate ⟨_,full⟩
  let best := pool.filter (fun T => rate T=rate M)
  have inside : M∈best := mem_filter.mpr ⟨hM,rfl⟩
  obtain ⟨S,hS,small⟩ := exists_min_image best card ⟨_,inside⟩
  obtain ⟨Sm,eq⟩ := mem_filter.mp hS
  refine ⟨S,(mem_filter.mp Sm).2,?_,?_⟩
  · simpa only [←card_univ] using eq.le.trans (least univ full)
  · intro T proper nonempty
    have ok : T∈pool := mem_filter.mpr ⟨mem_univ _,nonempty⟩
    refine lt_of_le_of_ne (eq.le.trans (least T ok)) ?_
    intro same
    exact (not_le_of_gt (card_lt_card proper)) (small T (mem_filter.mpr ⟨ok,same.symm.trans eq⟩))

/-- A curve avoiding the cut has all its excess incidence weight on the
complement. This is the weighted cut count in Lemma 5.7. -/
theorem cuts [Nonempty P] (inc : ∀ T : Finset P, (∑ l,((N l)∩T).card)=d*T.card)
    (crit : ∀ T : Finset P, T.Nonempty → T≠univ →
      cost N δ univ/(Fintype.card P:ℝ) < cost N δ T/T.card)
    (T : Finset P) (ne : T.Nonempty) (proper : T≠univ) :
    ((d:ℝ)-cost N δ univ/(Fintype.card P:ℝ))*T.card <
      ∑ l∈Balance.touched N T,weight N δ l := by
  classical
  let A := Balance.touched N T
  let m := cost N δ univ/(Fintype.card P:ℝ)
  have untouched : ∑ l∈Aᶜ,weight N δ l ≤ (∑ l,(((N l)∩Tᶜ).card:ℝ))-cost N δ Tᶜ := by
    rw [cost,←sum_sub_distrib]
    refine (sum_le_sum fun l hl => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ Aᶜ) fun l _ _ => sub_nonneg.mpr (fee_le N δ Tᶜ l))
    have outside : l∉A := mem_compl.mp hl
    have eq : N l ∩ Tᶜ=N l := inter_eq_left.mpr fun p hp => mem_compl.mpr fun pt =>
      outside (mem_filter.mpr ⟨mem_univ _,p,pt,hp⟩)
    simp only [weight,fee,eq,inter_univ,le_refl]
  have ic := (Nat.cast_inj (R:=ℝ)).mpr (inc Tᶜ)
  push_cast at ic
  have nt : Tᶜ.Nonempty := nonempty_iff_ne_empty.mpr fun h => proper ((compl_eq_empty_iff T).mp h)
  have hstrict := (lt_div_iff₀ (Nat.cast_pos.mpr nt.card_pos : (0:ℝ)<Tᶜ.card)).mp
    (crit Tᶜ nt ((compl_ne_univ_iff_nonempty T).mpr ne))
  have hc : (T.card:ℝ)+(Tᶜ.card:ℝ)=Fintype.card P := by exact_mod_cast card_add_card_compl T
  have split := sum_add_sum_compl A (weight N δ)
  have htot := total N δ inc
  change ((d:ℝ)-m)*T.card < ∑ l∈A,weight N δ l
  change m * (Tᶜ.card:ℝ) < cost N δ Tᶜ at hstrict
  change (∑ l,weight N δ l) = ((d:ℝ)-m)*Fintype.card P at htot
  rw [←hc,mul_add] at htot
  linarith only [untouched,ic,hstrict,split,htot]

end
end TightJoints.Capped
