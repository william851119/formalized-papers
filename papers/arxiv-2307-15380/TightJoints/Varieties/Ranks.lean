import TightJoints.Varieties.Basic
import KKEntropy.FlatCountsPriority
import Mathlib.RingTheory.Filtration

namespace TightJoints.Varieties
open Module Curves Finset
open scoped Classical
noncomputable section
variable {K P : Type*} [Field K] {d : ℕ} {V : Variety K d}

/-- The selected rational points on one variety. Singular points can be
used in the rank count, even though a variety at a joint must be smooth. -/
structure Sites (V : Variety K d) (P : Type*) where
  point : P → Point d K
  distinct : Function.Injective point
  onVariety : ∀ p, V.On (point p)

namespace Sites
open KKEntropy.Questions.FlatCounts.Jets (advance advance_ge before before_self before_succ)
variable (X : Sites V P)

abbrev ideal (p : P) : Ideal V.Ring := V.pointIdeal (X.point p) (X.onVariety p)

/-- T(v,n) from Tidor–Yu–Zhao [21], Section 5.2. -/
def residual (v : P → ℕ) (n : ℕ) : Submodule K (V.space n) where
  carrier := {f | ∀ p, f.val ∈ (X.ideal p) ^ v p}
  zero_mem' := fun _ => (Ideal.zero_mem _)
  add_mem' := by intro f g hf hg p; exact (X.ideal p ^ v p).add_mem (hf p) (hg p)
  smul_mem' := by intro c f hf p; exact ((X.ideal p ^ v p).restrictScalars K).smul_mem c (hf p)

theorem antitone (n : ℕ) : Antitone (fun v : P → ℕ => X.residual v n) :=
  fun _ _ le _ hf p => Ideal.pow_le_pow_right (le p) (hf p)

@[simp] theorem noConditions (n : ℕ) : X.residual 0 n = ⊤ := by
  apply eq_top_iff.mpr
  intro f _ p
  change f.val ∈ X.ideal p ^ (0 : ℕ)
  rw [Submodule.pow_zero,Ideal.one_eq_top]
  trivial

/-- Krull separation in the finite-dimensional space of degree-n functions.
No linear bound on the order of vanishing is assumed. -/
theorem point_exhaustion (p : P) (n : ℕ) : ∃ t : ℕ, ∀ f : V.space n, f.val ∈ X.ideal p ^ t → f=0 := by
  let A (t : ℕ) : Submodule K (V.space n) :=
    ((X.ideal p ^ t).restrictScalars K).comap (V.space n).subtype
  have anti : Antitone A := fun t s le _ hf => (Ideal.pow_le_pow_right (I := X.ideal p) le) hf
  have existsDim : ∃ m : ℕ, ∃ t : ℕ, finrank K (A t)=m := ⟨_,0,rfl⟩
  obtain ⟨t,ht⟩ := Nat.find_spec existsDim
  have stable (s : ℕ) (le : t≤s) : A t=A s := by
    have min := Nat.find_min' existsDim (show ∃ j,finrank K (A j)=finrank K (A s) from ⟨s,rfl⟩)
    exact (Submodule.eq_of_le_of_finrank_le (anti le) (ht ▸ min)).symm
  refine ⟨t,fun f hf => Subtype.ext ?_⟩
  have mem : ∀ s, f.val ∈ X.ideal p ^ s := by
    intro s
    rcases le_total s t with le|le
    · exact Ideal.pow_le_pow_right le hf
    · have eq : A t=A s := stable s le
      exact (show f∈A s from eq ▸ (show f∈A t from hf))
  have h : f.val ∈ ⨅ s : ℕ, X.ideal p ^ s := (Submodule.mem_iInf _).mpr mem
  rw [Ideal.iInf_pow_eq_bot_of_isDomain (X.ideal p) (V.pointIdeal_maximal ..).ne_top] at h
  exact (Submodule.mem_bot _).mp h

def cutoff [Fintype P] (n : ℕ) := univ.sup fun p => (X.point_exhaustion p n).choose

theorem exhausted [Fintype P] (n : ℕ) (v : P → ℕ) {p : P} (high : X.cutoff n < v p) :
    X.residual v n = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  apply (Submodule.mem_bot _).mpr
  apply (X.point_exhaustion p n).choose_spec f
  exact (Ideal.pow_le_pow_right ((le_sup (f := fun q => (X.point_exhaustion q n).choose)
    (mem_univ p)).trans high.le)) (hf p)

variable [DecidableEq P]
def increment (n : ℕ) (v : P → ℕ) (p : P) :=
  finrank K (X.residual v n) - finrank K (X.residual (advance v p) n)

theorem advance_space (n : ℕ) (v : P → ℕ) (p : P) :
    X.residual (advance v p) n = X.residual v n ⊓ X.residual (Pi.single p (v p+1)) n := by
  ext f
  refine ⟨fun hf => ⟨X.antitone n (advance_ge v p) hf,?_⟩,?_⟩
  · intro q
    by_cases same : q=p
    · subst q; simpa [advance] using hf p
    · rw [Pi.single_eq_of_ne same,Submodule.pow_zero,Ideal.one_eq_top]
      trivial
  · rintro ⟨hv,hs⟩ q
    by_cases same : q=p
    · subst q; simpa [advance] using hs p
    · simpa [advance,same] using hv q

theorem increment_antitone (n : ℕ) {v w : P → ℕ} (le : v≤w) {p : P} (same : v p=w p) :
    X.increment n w p ≤ X.increment n v p := by
  let U := X.residual v n
  let W := X.residual w n
  let S := X.residual (Pi.single p (v p+1)) n
  have inc : W≤U := X.antitone n le
  have join := Submodule.finrank_mono (sup_le_sup_right inc S)
  have hu := Submodule.finrank_sup_add_finrank_inf_eq U S
  have hw := Submodule.finrank_sup_add_finrank_inf_eq W S
  rw [increment,increment,X.advance_space,X.advance_space,←same]
  change finrank K W-finrank K ↥(W⊓S) ≤ finrank K U-finrank K ↥(U⊓S)
  omega

theorem rank_add (v : P→ℕ) (p : P) (n : ℕ) :
    X.increment n v p + finrank K (X.residual (advance v p) n) = finrank K (X.residual v n) :=
  Nat.sub_add_cancel (Submodule.finrank_mono (X.antitone n (advance_ge v p)))

end Sites
end
end TightJoints.Varieties
