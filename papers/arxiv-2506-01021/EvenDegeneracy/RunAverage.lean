import EvenDegeneracy.TwoRemovals
import EvenDegeneracy.RecordBounds
import EvenDegeneracy.Unconditioned
import EvenDegeneracy.AsymptoticsRecurrence

namespace EvenDegeneracy
open Finset Real Random Recurrence Asymptotics CliquePowers.Entropy
open scoped Classical
noncomputable section

/-- Bound the loss from either run by a union bound. The runs use the same graph. -/
theorem both_runs {Ω : Type*} [Fintype Ω] (P : Law Ω) (B C : Ω → Prop) {q : ℝ}
    (b : prob P (fun x => ¬B x)≤q) (c : prob P (fun x => ¬C x)≤q) :
    1-2*q≤prob P (fun x => B x ∧ C x) := by
  have upper := prob_union_le P (fun k : Bool => if k then fun x => ¬B x else fun x => ¬C x)
  have eq : (fun x => ∃ k : Bool,(if k then fun x => ¬B x else fun x => ¬C x) x) =
      (fun x => ¬(B x ∧ C x)) := by
    funext x
    simp [Bool.exists_bool]
    tauto
  rw [eq,prob_compl,Fintype.sum_bool] at upper
  simp only [Bool.false_eq_true,if_false,if_true] at upper
  linarith

/-- Each compatible observation is represented by a graph in its finite fiber.
The two vertex sets of the remaining graphs may depend on that representative. -/
theorem good_records {Ω Z : Type*} [Fintype Ω] (P : Law Ω) (Γ : Ω → Z) (ok good : Ω → Prop)
    {q ε m : ℝ} (q0 : 0≤q) (ε0 : 0≤ε) (ε1 : ε≤1) (m0 : 0≤m) (m1 : m≤1)
    (fixed : ∀x y,Γ x=Γ y → (ok x ↔ ok y)) (succeed : 1-q≤prob P ok)
    (localBound : ∀x,ok x → ∀ live : 0<prob P (fun y => Γ y=Γ x),
      (1-ε)*(1-m^2)≤prob (condition P (fun y => Γ y=Γ x) live) good) :
    (1-q-ε)*(1-m^2)≤prob P good := by
  classical
  let accept (z : Finset Ω) := ∃x,record Γ x=z ∧ ok x
  have yes (x) : accept (record Γ x) ↔ ok x := by
    constructor
    · rintro ⟨y,h,hy⟩
      exact (fixed y x ((record_eq ..).mp h)).mp hy
    · exact fun hx => ⟨x,rfl,hx⟩
  have congrLaw {C D : Ω → Prop} (e : C=D) (c : 0<prob P C) (d : 0<prob P D) :
      condition P C c=condition P D d := by subst D; rfl
  have integrated := average_transcripts P (record Γ) good accept
    (q:=(1-ε)*(1-m^2)) (by
      rintro z ⟨x,rfl,hx⟩ live
      have eq : (fun y => record Γ y=record Γ x)=(fun y => Γ y=Γ x) := funext (fun y => propext (record_eq Γ y x))
      have pos : 0<prob P (fun y => Γ y=Γ x) := eq ▸ live
      rw [congrLaw eq live pos]
      exact localBound x hx pos)
  have eq : (fun x => accept (record Γ x))=ok := funext (fun x => propext (yes x))
  rw [eq] at integrated
  have positive : 0≤1-m^2 := by nlinarith [mul_nonneg m0 (sub_nonneg.mpr m1)]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right succeed (mul_nonneg (sub_nonneg.mpr ε1) positive)).trans integrated)
  nlinarith [mul_nonneg (mul_nonneg q0 ε0) positive]

theorem window_sup_sq (b : ℝ) (n : ℕ) (f : ℕ → ℝ) (pos : ∀i,0≤f i) :
    (sizeWindow n (window b n)).sup' (window_nonempty b n) (fun i => f i^2)=
      ((sizeWindow n (window b n)).sup' (window_nonempty b n) f)^2 := by
  let W := sizeWindow n (window b n)
  have hw : W.Nonempty := window_nonempty b n
  obtain ⟨i,hi,eq⟩ := exists_mem_eq_sup' hw f
  rw [eq]
  refine le_antisymm (sup'_le _ _ (fun j hj => ?_)) (le_sup' (fun k => f k^2) hi)
  have h := (le_sup' f hj).trans_eq eq
  exact pow_le_pow_left₀ (pos _) h _

/-- Take the maximum over all allowed revealed vertex sets, induced graphs,
degree parities and total parities in Definition 2.2. -/
theorem all_observations {p α : ℝ} (hp : 0<p) (hq : p<1) (n : ℕ) {L : ℝ} (cap : L≤1)
    (every : ∀ A : Finset (Fin n), (A.card:ℝ)≤(n:ℝ)^(1-2*α) → ∀ G : SimpleGraph (Fin n),
      ∀ live : 0<prob (graphLaw (Fin n) p hp.le hq.le) (fun H => revealed A H=revealed A G),
      L ≤ prob (partiallyRevealed p hp.le hq.le A (revealed A G) live) EvenDegenerate) :
    L ≤ 1-failure α p hp.le hq.le n := by
  suffices failure α p hp.le hq.le n≤1-L by linarith
  apply max'_le
  intro x hx
  rcases mem_insert.mp hx with rfl|mem
  · linarith
  · obtain ⟨⟨A,G⟩,allowed,rfl⟩ := mem_image.mp mem
    have live := (graphLaw_positive hp hq G).trans_le (mass_le_prob _ (fun H => revealed A H=revealed A G) rfl)
    rw [failureAt_eq _ _ _ _ live,prob_compl]
    linarith [every A (mem_filter.mp allowed).2 G live]

end
end EvenDegeneracy
