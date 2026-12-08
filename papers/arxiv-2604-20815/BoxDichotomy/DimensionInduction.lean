import BoxDichotomy.CanonicalExtremum
import BoxDichotomy.SliceCount

namespace BoxDichotomy
open Finset
open scoped Classical
noncomputable section
universe u
variable {P : Type*} [Fintype P] [Nonempty P]

/-- Section 4.4. The same constant works in every dimension: a slice uses
the preceding dimension, and the other case uses the canonical bound for P. -/
theorem upper_induction (t M : ℕ)
    (line : ∀ (T : Type u) [Fintype T] [Nonempty T] [Subsingleton T]
      (F : P→Finset T) (n : P→ℕ),z F n t≤M*g t n)
    (canon : ∀ n : P→ℕ,z canonical n t≤M*g t n) :
    ∀ (D : Type u) [Fintype D] [Nonempty D] (F : P→Finset D) (n : P→ℕ),
      ¬TwoCoherent F→z F n t≤M*g t n := by
  classical
  suffices h : ∀ d (D : Type u) [Fintype D] [Nonempty D],Fintype.card D=d →
      ∀ (F : P→Finset D) (n : P→ℕ),¬TwoCoherent F→z F n t≤M*g t n by
    intro D _ _ F n nc
    exact h (Fintype.card D) D rfl F n nc
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro D _ _ size F n nc
    cases subsingleton_or_nontrivial D with
    | inl sub => exact line D F n
    | inr nt =>
      by_cases sep : ∀ (c : D) (i j : P),c∉F i→c∉F j→i=j
      · exact (canonical_transfer nc sep).trans (canon n)
      · push Not at sep
        obtain ⟨c,a,b,ha,hb,ab⟩ := sep
        obtain ⟨other,ne⟩ := exists_ne c
        letI : Nonempty (Rem c) := ⟨⟨other,ne⟩⟩
        have smaller : Fintype.card (Rem c)<d := by
          rw [←size]
          exact Fintype.card_subtype_lt (p:=fun j=>j≠c) (x:=c) (by simp)
        have prior (m : P→ℕ) := ih _ smaller (Rem c) rfl (cutDir c F) m (claim4_8 c F nc)
        apply z_le
        intro B dir free
        have bound := slice_transfer B dir ab ha hb t M (fun s=>
          (edgeCount_le_z (slice B c s.val) (slice_dir B dir c s.val) (slice_free B c s.val t free)).trans (prior _))
        simpa only [Fintype.card_fin] using bound

end
end BoxDichotomy
