import TightJoints.MassCompact
import KKEntropy.Joints.Balancing

namespace TightJoints
open Finset Filter KKEntropy.Joints
open scoped Topology Classical
noncomputable section
variable {P L : Type*} [Fintype P] [Fintype L] [Nonempty P]

/-- Equalize the incidence scores of nonempty classes by the gap argument
and compactness, allowing zero weights. -/
theorem Mass.balance (N : L → Finset P) (w : L → ℝ) (μ : ℝ)
    (live : ∀ l,(N l).Nonempty) (pos : ∀ l,0≤w l)
    (total : (∑ l,w l)=μ*Fintype.card P)
    (cut : ∀ T : Finset P, T.Nonempty → T≠univ →
      μ*T.card < ∑ l∈KKEntropy.Joints.Balance.touched N T,w l) :
    ∃ y : P → ℝ, (∀ p,0<y p) ∧ ∀ p,Mass.score N w y p=μ := by
  obtain ⟨z,hp,scores⟩ := GapEnergy.lemma3_13 (Mass.score N w)
    (Mass.continuous_score _ live w) (∑ l,w l) (Mass.sum_score _ live w)
    (Mass.cut_conditions _ live w pos μ total cut)
  have avg : (∑ l,w l)/(Fintype.card P:ℝ)=μ := by
    rw [total,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]
  rw [avg] at scores
  exact Mass.realize _ live w μ cut z hp scores

/-- Classes with no marked points can be included with weight zero. -/
theorem Mass.balance_allow_empty (N : L → Finset P) (w : L → ℝ) (μ : ℝ)
    (empty : ∀ l,¬(N l).Nonempty → w l=0) (pos : ∀ l,0≤w l)
    (total : (∑ l,w l)=μ*Fintype.card P)
    (cut : ∀ T : Finset P, T.Nonempty → T≠univ →
      μ*T.card < ∑ l∈KKEntropy.Joints.Balance.touched N T,w l) :
    ∃ y : P → ℝ, (∀ p,0<y p) ∧ ∀ p,Mass.score N w y p=μ := by
  classical
  let A (l : L) := if (N l).Nonempty then N l else univ
  have live (l : L) : (A l).Nonempty := by
    by_cases h : (N l).Nonempty <;> simp [A,h,univ_nonempty]
  have eq (T : Finset P) : (∑ l∈Balance.touched A T,w l) = ∑ l∈Balance.touched N T,w l := by
    simp only [Balance.touched,sum_filter]
    apply sum_congr rfl
    intro l _
    by_cases h : (N l).Nonempty
    · simp [A,h]
    · simp [empty l h]
  obtain ⟨y,hy,h⟩ := Mass.balance A w μ live pos total
    (fun T ne proper => eq T ▸ cut T ne proper)
  refine ⟨y,hy,fun p => Eq.trans ?_ (h p)⟩
  apply sum_congr rfl
  intro l _
  by_cases ne : (N l).Nonempty
  · simp [A,ne]
  · simp [empty l ne]

variable {K : Type*} [Field K] {d : ℕ}

namespace Configuration
variable (C : KKEntropy.Joints.Configuration K P L d)

omit [Nonempty P] in
/-- The point score σ in Lemma 3.11 is the sum of its individual line shares. -/
theorem score_eq (z : P → ℝ) (p : P) :
    Mass.score C.linePoints (fun l => (C.lineWeight l:ℝ)) z p =
      ∑ i, (C.lineWeight (C.pick p i):ℝ)*z p/(∑ q∈C.linePoints (C.pick p i),z q) := by
  classical
  have eq : univ.filter (fun l => p∈C.linePoints l)=C.star p := by ext l; simp
  simp only [Mass.score,Mass.share,mul_ite,mul_zero,←sum_filter,eq,Configuration.star,
    sum_image (fun i _ j _ h => C.pick_injective p h),mul_div_assoc]

/-- The critical-configuration argument of Lemmas 3.11, 3.13 and 3.14,
including passage from equal limiting scores to positive exact priorities. -/
theorem lemma3_11 (critical : C.Critical) (used : C.linesOn univ=univ) :
    ∃ z : P → ℝ, (∀ p,0<z p) ∧ ∀ p,
      (∑ i, (C.lineWeight (C.pick p i):ℝ)*z p/(∑ q∈C.linePoints (C.pick p i),z q)) =
        (d:ℝ)-(Fintype.card L:ℝ)/Fintype.card P := by
  let w (l : L) : ℝ := C.lineWeight l
  let μ := (d:ℝ)-(Fintype.card L:ℝ)/Fintype.card P
  have live (l : L) := (C.linePoints_nonempty_iff l).mpr (used ▸ mem_univ l)
  have cut := C.balancing_cuts critical used
  have total := C.balancing_total used
  obtain ⟨y,hy,answer⟩ := Mass.balance C.linePoints w μ live (fun l => Nat.cast_nonneg _) total cut
  exact ⟨y,hy,fun p => (score_eq C y p).symm.trans (answer p)⟩

end Configuration
end
end TightJoints
