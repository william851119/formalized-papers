import TightJoints.Varieties.WeightedContinuity
import TightJoints.Varieties.WeightedBalance

namespace TightJoints.Varieties
open Curves Module Finset Filter Real
open KKEntropy.Questions.FlatCounts.Balance (lower)
open scoped Classical Topology
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Fintype L] {d : ℕ}

/-- Connectedness in the support of the positive marginal incidences. -/
def ConnectedSupport (w : P→L→ℝ) : Prop :=
  ∀ S : Finset P,S.Nonempty → S≠univ → ∃ p∈S,∃ q∉S,∃l,0<w p l ∧ 0<w q l

namespace Incidences
variable {V : L→Variety K d} (C : Incidences V P)

theorem balanced_counts (tag : P→ℕ) (ht : Function.Injective tag)
    (w : P→L→ℝ) (wn : ∀p l,0≤w p l) (ω : P→ℝ) (ωp : ∀p,0<ω p)
    (marked : ∀p l,p∈C.sites l ↔ 0<w p l) (conn : ConnectedSupport w)
    {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∃ a : P→ℤ,∀p q,
      objective (w q) (ω q) (C.normCount tag n a q) ≤
        objective (w p) (ω p) (C.normCount tag n a p)+(Fintype.card P:ℝ)*ε := by
  filter_upwards [C.objective_change tag ht w wn ω ep] with n change
  let b (a : P→ℤ) (p : P) (l : L) := C.count tag a (n+1) p l
  let scale (u : L→ℕ) (l : L) : ℝ := (V l).factor n * u l
  let F (p : P) (u : L→ℕ) := objective (w p) (ω p) (scale u)
  have nn (u l) : 0≤scale u l := mul_nonneg ((V l).factor_pos _).le (Nat.cast_nonneg _)
  have mono {u v : L→ℕ} (le : u≤v) : scale u≤scale v := fun l =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le l)) ((V l).factor_pos _).le
  have bound (a p l) : b a p l < (V l).dimension (n+1)+1 := Nat.lt_succ_of_le
    ((single_le_sum (f:=fun j => b a j l) (fun _ _ => Nat.zero_le _) (mem_univ p)).trans (C.capacity tag ht a _ l))
  let enc (a p) (l : L) : Fin ((V l).dimension (n+1)+1) := ⟨b a p l,bound a p l⟩
  let values := univ.image fun z : P × ((l : L)→Fin ((V l).dimension (n+1)+1)) => F z.1 (fun l => (z.2 l).val)
  apply weighted_handicap b F values (fun a p => mem_image.mpr ⟨(p,enc a p),mem_univ _,rfl⟩)
    (fun a p => div_nonneg (prod_nonneg (fun l _ => rpow_nonneg (nn _ l) _)) (ωp p).le)
    (fun p u _ le => objective_mono (wn p) (ωp p).le (nn u) (mono le)) ep.le
    (fun a S p h l => C.count_high tag a _ S h l) (fun a S p h l => C.count_low tag a _ S h l) change
  · intro a S p yes high eq
    funext l
    by_cases used : 0<w p l
    · have same := objective_rigid (wn p) (ωp p) (nn (b (lower a S 1) p))
        (mono (fun l => C.count_high tag a _ S yes l)) high eq l used
      exact_mod_cast (mul_left_cancel₀ ((V l).factor_pos n).ne' same)
    · have unused := mt (marked p l).mp used
      simp [b,count,unused]
  · intro a S l
    exact C.count_conservation tag ht (lower a S 1) a (n+1) l
  · intro a S ne proper
    obtain ⟨p,yes,q,no,l,wp,wq⟩ := conn S ne proper
    obtain ⟨t,zero⟩ := C.count_exhaust tag a (n+1) S yes no l ((marked _ _).mpr wp) ((marked _ _).mpr wq)
    refine ⟨t,p,yes,?_⟩
    have van : (scale (b (lower a S t) p) l)^(w p l)=0 := by simp [scale,b,zero,zero_rpow wp.ne']
    change (∏l,(scale (b (lower a S t) p) l)^(w p l))/ω p=0
    rw [prod_eq_zero (mem_univ l) van,zero_div]

end Incidences
end
end TightJoints.Varieties
