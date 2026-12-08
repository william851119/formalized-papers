import VertexMinor.RectanglePlacement
import VertexMinor.SideAlignment
import VertexMinor.BipartiteFairRealization

namespace VertexMinor.Bipartite
open Matrix EvenDegeneracy.Random CliquePowers.Entropy Align
open scoped Classical
noncomputable section

private theorem fair_placement_of {u v l r m d k : ℕ} (hm : 2≤m) (size : u+v+l+r=k)
    (Y : Mat (Fin u⊕Fin l) (Fin v⊕Fin r))
    (aligned :
        prob (flatLaw (Mat ((Fin u⊕Fin l)⊕Fin d) ((Fin v⊕Fin r)⊕Fin d)))
          (fun B=>¬∀ C : Mat (Fin u⊕Fin l) (Fin v⊕Fin r), (ofMatrix B).MinorOn
            (crossMap Function.Embedding.inl Function.Embedding.inl) (ofMatrix C)) ≤
          (2:ℝ)^(2*((u+l)*(v+r)))*(7/8:ℝ)^d) :
    prob (iidBits (1/2) (by norm_num) (by norm_num) (PreL v l m d × PreR u r m d))
      (fun x=>¬(ofMatrix (Function.curry x)).MinorOn
        (labels (keepL v l m d) (keepR u r m d)) (ofMatrix Y)) ≤
      (2:ℝ)^(2*k^2)*(7/8:ℝ)^d + 2*(m:ℝ)^k/(2:ℝ)^m := by
  let lEq := (Equiv.sumAssoc (Fin u) (Fin l) (Fin d)).symm
  let rEq := (Equiv.sumAssoc (Fin v) (Fin r) (Fin d)).symm
  let rename := Matrix.reindex (α:=Bit) lEq rEq
  let missing (B : Mat ((Fin u⊕Fin l)⊕Fin d) ((Fin v⊕Fin r)⊕Fin d)) :=
    ¬∀ C : Mat (Fin u⊕Fin l) (Fin v⊕Fin r), (ofMatrix B).MinorOn
      (crossMap Function.Embedding.inl Function.Embedding.inl) (ofMatrix C)
  let bad (B : Mat (Idx u (Fin l⊕Fin d)) (Idx v (Fin r⊕Fin d))) := missing (rename B)
  let f := twoInclusion m u v (Fin l⊕Fin d) (Fin r⊕Fin d)
  let g := labels (keepL v l m d) (keepR u r m d)
  let fail (A : Mat (PreL v l m d) (PreR u r m d)) := ¬(ofMatrix A).MinorOn g (ofMatrix Y)
  have sub : ∀ A, fail A → ∀ B, (ofMatrix A).MinorOn f (ofMatrix B) → bad B := by
    intro A no B reachable all
    have good := (reachable.trans (reindex_minor B lEq rEq)).trans (all Y)
    apply no
    convert good using 1
    ext ((x|x)|(x|x)) <;> rfl
  let lawEq : ((PreL v l m d × PreR u r m d) → Bit) ≃ Mat (PreL v l m d) (PreR u r m d) :=
    Equiv.curry _ _ _
  rw [←flat_iid]
  change prob (flatLaw _) (fun x=>fail (lawEq x))≤_
  rw [flat_prob_equiv]
  have bound := twoSide_bound (Fin l⊕Fin d) (Fin r⊕Fin d) hm (show u≤k by omega) (show v≤k by omega) bad
  have rename_law := flat_prob_equiv rename missing
  change prob _ bad=_ at rename_law
  rw [rename_law] at bound
  apply (prob_mono _ _ _ sub).trans (bound.trans (add_le_add_left _ _))
  apply aligned.trans
  have size' : (u+l)*(v+r)≤k*k := Nat.mul_le_mul (by omega) (by omega)
  rw [sq]
  gcongr
  norm_num

/-- A fixed target on arbitrarily placed original roots has an ordered pivot
minor certificate except for the alignment and realization failure probabilities. -/
theorem fair_placement_failure {u v l r m d k : ℕ} (hm : 2≤m) (size : u+v+l+r=k)
    (Y : Mat (Fin u⊕Fin l) (Fin v⊕Fin r)) :
    prob (iidBits (1/2) (by norm_num) (by norm_num) (PreL v l m d × PreR u r m d))
      (fun x=>¬(ofMatrix (Function.curry x)).MinorOn
        (labels (keepL v l m d) (keepR u r m d)) (ofMatrix Y)) ≤
      (2:ℝ)^(2*k^2)*(7/8:ℝ)^d + 2*(m:ℝ)^k/(2:ℝ)^m := by
  apply fair_placement_of hm size Y
  simpa only [Fintype.card_sum,Fintype.card_fin] using
    fair_minor_failure (I:=Fin u⊕Fin l) (J:=Fin v⊕Fin r) (r:=d)

end
end VertexMinor.Bipartite
