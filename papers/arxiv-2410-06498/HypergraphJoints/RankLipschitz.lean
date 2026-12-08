import HypergraphJoints.FlatRanks

namespace HypergraphJoints.Pattern.Configuration
open KKEntropy.Questions.FlatCounts Finset Function
open scoped Classical
noncomputable section

private theorem integer_change (f : ℤ→ℤ) (D : ℤ) (unit : ∀u,|f (u+1)-f u|≤D) (u v : ℤ) :
    |f v-f u|≤|v-u| * D := by
  have steps (x : ℤ) (j : ℕ) : |f (x+j)-f x|≤(j:ℤ)*D := by
    induction j with
    | zero => simp
    | succ j ih =>
      have tri := abs_sub_le (f (x+j+1)) (f (x+j)) (f x)
      rw [Nat.cast_succ,←add_assoc,add_mul,one_mul]
      linarith [unit (x+j)]
  have forward (x y : ℤ) (le : x≤y) : |f y-f x|≤|y-x| * D := by
    have pos := sub_nonneg.mpr le
    simpa only [Int.toNat_of_nonneg pos,add_sub_cancel,abs_of_nonneg pos] using steps x (y-x).toNat
  rcases le_total u v with le|le
  · exact forward _ _ le
  · simpa only [abs_sub_comm (f u) (f v),abs_sub_comm u v] using forward _ _ le

private theorem replace_coordinates {P : Type*} [Fintype P] [DecidableEq P]
    (f : (P→ℤ)→ℤ) (p : P) (D : ℤ) (step : ∀u q,q≠p →
      |f (update u q (u q+1))-f u|≤D) (a b : P→ℤ) (same : a p=b p) :
    |f b-f a|≤(∑q,|b q-a q|)*D := by
  let mix (S : Finset P) (q : P) := if q∈S then b q else a q
  have bound (S : Finset P) : |f (mix S)-f a|≤(∑q∈S,|b q-a q|)*D := by
    induction S using Finset.induction_on with
    | empty => simp [mix]
    | @insert q S out ih =>
      let g (z : ℤ) := f (update (mix S) q z)
      have first : update (mix S) q (a q)=mix S := by
        rw [show a q=mix S q by simp [mix,out],update_eq_self]
      have next : update (mix S) q (b q)=mix (insert q S) := by
        funext j
        by_cases eq : j=q <;> simp [eq,mix]
      have localBound : |f (mix (insert q S))-f (mix S)| ≤ |b q-a q| * D := by
        by_cases eq : q=p
        · subst q; rw [←next,←same,first]; simp
        have unit (v : ℤ) : |g (v+1)-g v|≤D := by
          simpa [g,update_idem] using step (update (mix S) q v) q eq
        simpa only [g,first,next] using integer_change g D unit (a q) (b q)
      rw [sum_insert out,add_mul]
      exact (abs_sub_le _ (f (mix S)) _).trans (add_le_add localBound ih)
  simpa [mix] using bound univ

private theorem assigned_lipschitz {P K : Type*} [Field K] [Fintype P] [DecidableEq P]
    {k : ℕ} (x : P→Fin k→K) (inj : Injective x) (tag : P→ℕ) (a b : P→ℤ) (n : ℕ) (p : P) :
    |(Jets.assigned x tag b (n+1) p:ℤ)-(Jets.assigned x tag a (n+1) p:ℤ)| ≤
      (∑q,|(b q-b p)-(a q-a p)|)*(((n+1+k).choose k-(n+k).choose k:ℕ):ℤ) := by
  let f (u : P→ℤ) : ℤ := Jets.assigned x tag u (n+1) p
  let D : ℤ := ((n+1+k).choose k-(n+k).choose k:ℕ)
  have shift (u : P→ℤ) : f (fun q=>u q-u p)=f u := by
    apply congrArg Nat.cast
    apply le_antisymm <;> apply Jets.assigned_mono <;> intro q <;> simp
  have step (u : P→ℤ) (q : P) (eq : q≠p) : |f (update u q (u q+1))-f u|≤D := by
    obtain ⟨lo,up⟩ := Jets.assigned_unit x inj tag u n eq.symm
    dsimp [f,D]
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast lo))]
    omega
  have h := replace_coordinates f p D step (fun q=>a q-a p) (fun q=>b q-b p) (by simp)
  simpa only [shift] using h

variable {d r : ℕ} {K P : Type*} [Field K] [Fintype P] {H : Pattern d r}
    {L : Fin r→Type*} (C : Configuration K H P L)

/-- Lemma 4.4 with the exact finite binomial layer replacing its asymptotic
display. The sum ranges over every marked point of the flat. -/
theorem lemma4_4 (tag : P→ℕ) (a b : P→ℤ) (n : ℕ) (i : Fin r) (l : L i) (p : C.sites i l) :
    |(C.rankCount tag b (n+1) p.val i l:ℤ)-(C.rankCount tag a (n+1) p.val i l:ℤ)|≤
      (∑q : C.sites i l,|(b q.val-b p.val)-(a q.val-a p.val)|)*
      (((n+1+H.dim i).choose (H.dim i)-(n+H.dim i).choose (H.dim i):ℕ):ℤ) := by
  classical
  rw [rankCount_at,rankCount_at]
  exact assigned_lipschitz (C.coordinates i l) (C.coordinates_injective i l) ..

end
end HypergraphJoints.Pattern.Configuration
