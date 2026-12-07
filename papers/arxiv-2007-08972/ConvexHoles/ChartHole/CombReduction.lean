import ConvexHoles.ChartHole.CombSides
import ConvexHoles.ChartHole.CombChain

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- If no height-prefix fork has two large children, the small branches on
one side of a largest-child path yield a closed-hull-empty set of size k. -/
theorem nogood_split_clean {n m : ℕ} (S : Finset (Space (n+1))) (w : Space (n+1) → BinaryWord m)
    (z : BinaryWord m → ℝ) (D M k : ℕ) (hk : 0<k) (size : D+2*combThreshold D M k<S.card)
    (mono : StrictMono z) (last : ∀ x ∈ S, x (Fin.last n)=z (w x))
    (columns : ∀ t, (S.filter (fun x => x 0=t)).card ≤ D)
    (heights : ∀ t, (S.filter (fun x => x (Fin.last n)=t)).card ≤ D)
    (noFork : ∀ p : Prefix, (treeCell S w (p.child false)).card<M ∨
      (treeCell S w (p.child true)).card<M) (chords : SplitChord S w) :
    ∃ A, A.card=k ∧ CleanHole S A := by
  obtain ⟨T,b,rank,sz,sub,layers,ordered,chord,transfer⟩ :=
    comb_side_data S w z D M k size mono last heights noFork chords
  have cap (t : ℝ) : (T.filter (fun e => combX n e=t)).card ≤ D :=
    (card_le_card (filter_subset_filter _ sub)).trans (columns t)
  obtain ⟨A,hA,hole⟩ := comb_clean_hole (combX n) (combZ n b) T rank D M k hk sz cap layers ordered chord
  exact ⟨A,hA,transfer A hole⟩

end
end ConvexHoles
