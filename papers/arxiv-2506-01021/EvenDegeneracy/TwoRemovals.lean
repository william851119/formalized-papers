import EvenDegeneracy.PairedSides
import EvenDegeneracy.Random.Failure

namespace EvenDegeneracy
open Finset CliquePowers.Entropy Random
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V]

theorem lift_induced (G : SimpleGraph V) (S : Finset V) {T U : Finset S}
    (rem : Eliminates (G.induce (S : Set V)) T U) :
    Eliminates G (T.map (Function.Embedding.subtype _)) (U.map (Function.Embedding.subtype _)) := by
  induction rem with
  | refl => exact .refl _
  | @step T U v mem legal _ ih =>
    apply Eliminates.step v.val (mem_map.mpr ⟨v,mem,rfl⟩)
    · have counts : neighborCount G (T.map (Function.Embedding.subtype _)) v.val =
          neighborCount (G.induce (S : Set V)) T v := by
        unfold neighborCount
        rw [filter_map,card_map]
        rfl
      rwa [counts]
    · rw [map_erase] at ih
      exact ih

/-- A successful run on either remaining induced graph completes an
elimination order for the original graph. -/
theorem finish_removal [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (run : Eliminates G univ S) (valid : EvenDegenerate (G.induce (S : Set V))) : EvenDegenerate G := by
  obtain ⟨T,small,finish⟩ := valid
  have lifted := lift_induced G S finish
  have start : (univ : Finset S).map (Function.Embedding.subtype _) = S := by
    ext v
    constructor
    · intro h
      obtain ⟨v,_,rfl⟩ := mem_map.mp h
      exact v.prop
    · intro hv
      exact mem_map.mpr ⟨⟨v,hv⟩,mem_univ _,rfl⟩
  rw [start] at lifted
  exact ⟨_,by simpa using small,run.trans lifted⟩

variable {X Y Ω Z : Type*} [Fintype X] [Fintype Y] [Fintype Ω] [Fintype Z]

/-- The independent comparison graphs in Proposition 5.5 have joint failure
probability equal to the product of the two failure probabilities. -/
theorem one_remnant_succeeds (P : Law X) (Q : Law Y) (actual : Law (X×Y))
    (goodB : X → Prop) (goodC : Y → Prop) {ε m : ℝ} (close : Close ε actual (independentPair P Q))
    (loss : ε≤1) (b : prob P (fun x => ¬goodB x)≤m) (c : prob Q (fun y => ¬goodC y)≤m) :
    (1-ε)*(1-m^2) ≤ prob actual (fun z => goodB z.1 ∨ goodC z.2) := by
  have ref := prob_rectangle P Q (fun x => ¬goodB x) (fun y => ¬goodC y)
  have factor : prob (independentPair P Q) (fun z => goodB z.1 ∨ goodC z.2) =
      1 - prob P (fun x => ¬goodB x)*prob Q (fun y => ¬goodC y) := by
    have complement := prob_compl (independentPair P Q) (fun z => ¬goodB z.1 ∧ ¬goodC z.2)
    simpa only [not_and_or,not_not,ref] using complement
  have product := mul_le_mul b c (prob_nonneg _ _) ((prob_nonneg _ _).trans b)
  have h := (event_bounds _ _ close (fun z => goodB z.1 ∨ goodC z.2)).1
  rw [factor] at h
  apply le_trans _ h
  exact mul_le_mul_of_nonneg_left (by simpa [sq] using sub_le_sub_left product 1) (sub_nonneg.mpr loss)

/-- Average a uniform lower bound over the successful transcript fibers.
The other transcripts contribute a nonnegative probability. -/
theorem average_transcripts (P : Law Ω) (Γ : Ω → Z) (good : Ω → Prop) (successful : Z → Prop)
    {q : ℝ} (bounds : ∀ z, successful z → ∀ h : 0<prob P (fun o => Γ o=z),
        q≤prob (condition P (fun o => Γ o=z) h) good) :
    prob P (fun o => successful (Γ o))*q ≤ prob P good := by
  rw [←prob_after_push,prob_sum_fibers P Γ good]
  change (∑ z,if successful z then (push P Γ).mass z else 0)*q ≤ _
  rw [sum_mul]
  apply sum_le_sum
  intro z _
  by_cases win : successful z
  · rw [if_pos win,prob_push]
    rcases (prob_nonneg P (fun o => Γ o=z)).eq_or_lt with dead|live
    · rw [←dead,zero_mul]; exact prob_nonneg _ _
    · have bound := bounds z win live
      rw [prob_condition,le_div_iff₀ live] at bound
      simpa [and_comm,mul_comm] using bound
  · rw [if_neg win,zero_mul]; exact prob_nonneg _ _

/-- Section 5.3, the deduction of (5.5) from the removal and comparison
estimates. Each successful transcript fixes the two residual vertex sets,
so the two types and their graph laws may depend on the transcript. -/
theorem two_removal_bound (P : Law Ω) (Γ : Ω → Z) (good : Ω → Prop) (ok : Z → Prop)
    {B C : Z → Type*} [∀ z, Fintype (B z)] [∀ z, Fintype (C z)]
    (remnants : ∀ z, Ω → B z × C z) (left : ∀ z, B z → Prop) (right : ∀ z, C z → Prop)
    (QB : ∀ z, Law (B z)) (QC : ∀ z, Law (C z)) {ε η m : ℝ}
    (loss : ε≤1) (nonneg : 0≤ε) (eta : 0≤η) (m0 : 0≤m) (m1 : m≤1)
    (removal : 1-η ≤ prob P (fun o => ok (Γ o)))
    (close : ∀ z, ok z → ∀ live : 0<prob P (fun o => Γ o=z),
      Close ε (push (condition P (fun o => Γ o=z) live) (remnants z)) (independentPair (QB z) (QC z)))
    (boundB : ∀ z, ok z → prob (QB z) (fun x => ¬left z x)≤m)
    (boundC : ∀ z, ok z → prob (QC z) (fun y => ¬right z y)≤m)
    (finish : ∀ z, ok z → ∀ o, Γ o=z → left z (remnants z o).1 ∨ right z (remnants z o).2 → good o) :
    (1-η-ε)*(1-m^2)≤prob P good := by
  have lower : ∀ z, ok z → ∀ live : 0<prob P (fun o => Γ o=z),
      (1-ε)*(1-m^2)≤prob (condition P (fun o => Γ o=z) live) good := by
    intro z hz live
    have h := one_remnant_succeeds (QB z) (QC z) _ (left z) (right z)
      (close z hz live) loss (boundB z hz) (boundC z hz)
    rw [prob_after_push] at h
    apply h.trans
    rw [prob_condition,prob_condition]
    exact div_le_div_of_nonneg_right (prob_mono _ _ _ (fun o ⟨win,eq⟩ => ⟨finish z hz o eq win,eq⟩)) live.le
  have non : 0≤1-m^2 := by nlinarith [mul_nonneg m0 (sub_nonneg.mpr m1)]
  have both := average_transcripts P Γ good ok lower
  apply le_trans _ both
  calc
    _ ≤ (1-η)*((1-ε)*(1-m^2)) := by nlinarith [mul_nonneg (mul_nonneg eta nonneg) non]
    _ ≤ _ := mul_le_mul_of_nonneg_right removal (mul_nonneg (sub_nonneg.mpr loss) non)

end
end EvenDegeneracy
