import VertexMinor.AlignTranspose
import EvenDegeneracy.Random.Failure

namespace VertexMinor.Bipartite.Align
open Matrix EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section

/-- The mass of successful alignments whose labelled output lies in E.
In particular the success event preserves the full fair matrix law. -/
theorem two_prob (m a b : ℕ) (L R : Type*) [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (E : Mat (Idx a L) (Idx b R) → Prop) :
    prob (flatLaw _) (accepts (twoRun m a b) E)=success m a*success m b*prob (flatLaw _) E := by
  let E₂ (D : Mat (Idx b R) (Idx a L)) := E D.transpose
  let ok := accepts (run m b (L:=R) (R:=Idx a L)) E₂
  let E₁ (B : Mat (Idx a (Idx b L)) (Idx m R)) := ok (secondInput m a b L R B)
  have events : accepts (twoRun m a b) E=accepts (run m a) E₁ := by
    funext A
    cases h₁ : run m a A with
    | none => simp [twoRun,h₁,accepts]
    | some B =>
      cases h₂ : run m b (secondInput m a b L R B) with
      | none => simp [accepts,twoRun,E₁,ok,h₁,h₂]
      | some D => simp [accepts,twoRun,E₁,ok,E₂,h₁,h₂]
  have phase₁ := run_prob m a (Idx b L) (Idx m R) E₁
  have rel := flat_prob_equiv (secondInput m a b L R) ok
  have phase₂ := run_prob m b R (Idx a L) E₂
  have tr := flat_prob_equiv (transposeEquiv (Idx b R) (Idx a L)) E
  rw [events,phase₁,show prob _ E₁=_ from rel,show prob _ ok=_ from phase₂,show prob _ E₂=_ from tr]
  ring

/-- Ascoli et al., Lemma 4.9, applied successively on the two sides.
The test may be any bad event on the correctly aligned retained rectangle.
The prescribed targets in both directions keep their original names. -/
theorem twoSide_bound {m a b k : ℕ} (L R : Type*) [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (hm : 2≤m) (ha : a≤k) (hb : b≤k) (Bad : Mat (Idx a L) (Idx b R)→Prop) :
    prob (flatLaw _) (fun A : Mat (Idx m (Idx b L)) (Idx a (Idx m R)) =>
      ∀ D, (ofMatrix A).MinorOn (twoInclusion m a b L R) (ofMatrix D) → Bad D) ≤
      prob (flatLaw _) Bad + 2*(m:ℝ)^k/(2:ℝ)^m := by
  let Good (D : Mat (Idx a L) (Idx b R)) := ¬Bad D
  have sub := prob_mono (flatLaw _) _ (fun A=>¬accepts (twoRun m a b) Good A)
      (fun A (h : ∀ D, (ofMatrix A).MinorOn (twoInclusion m a b L R) (ofMatrix D) → Bad D)
        ⟨D,ok,good⟩ => good (h D (two_minor m a b ok)))
  rw [prob_compl,two_prob] at sub
  have compl : prob (flatLaw _) Good = 1-prob (flatLaw _) Bad := prob_compl _ Bad
  rw [compl] at sub
  apply sub.trans
  have h₁ := failure_bound hm ha
  have h₂ := failure_bound hm hb
  obtain ⟨pos₁,le₁⟩ := success_range m a
  obtain ⟨pos₂,le₂⟩ := success_range m b
  have err : 1-success m a*success m b ≤ (1-success m a)+(1-success m b) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr le₁) (sub_nonneg.mpr le₂)]
  have bad := prob_nonneg (flatLaw _) Bad
  have prod := mul_le_one₀ le₁ pos₂ le₂
  rw [mul_div_assoc]
  nlinarith only [h₁,h₂,err,mul_nonneg bad (sub_nonneg.mpr prod)]

end
end VertexMinor.Bipartite.Align
