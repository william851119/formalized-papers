import ConvexHoles.ChartHole.CombChainSelect
import ConvexHoles.ChartHole.WordLayers
import ConvexHoles.ChartHole.Common

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

def combX (n : ℕ) : Space (n+1) →L[ℝ] ℝ := EuclideanSpace.proj 0

def combZ (n : ℕ) (b : Bool) : Space (n+1) →L[ℝ] ℝ :=
  if b then EuclideanSpace.proj (Fin.last n) else -EuclideanSpace.proj (Fin.last n)

def SplitChord {n m : ℕ} (S : Finset (Space (n+1))) (w : Space (n+1) → BinaryWord m) : Prop :=
  ∀ (p : Prefix) (b : Bool), ∀ a ∈ treeCell S w (p.child (!b)),
    ∀ u ∈ treeCell S w (p.child (!b)), ∀ v ∈ treeCell S w (p.child b),
    ∀ s : ℝ, 0<s → s<1 → combX n u=(1-s)*combX n a+s*combX n v → combX n a≠combX n v →
    combZ n b u < (1-s)*combZ n b a+s*combZ n b v

private theorem side_iff {n m : ℕ} {b : Bool} {a u : Space (n+1)}
    {w : Space (n+1) → BinaryWord m} {z : BinaryWord m → ℝ} (mono : StrictMono z)
    (ha : a (Fin.last n)=z (w a)) (hu : u (Fin.last n)=z (w u)) :
    onSide b (w a) (w u) ↔ combZ n b a < combZ n b u := by
  cases b
  · change w u < w a ↔ -(a (Fin.last n)) < -(u (Fin.last n))
    rw [ha,hu,neg_lt_neg_iff,mono.lt_iff_lt]
  · change w a < w u ↔ a (Fin.last n) < u (Fin.last n)
    rw [ha,hu,mono.lt_iff_lt]

private theorem big_side {n m : ℕ} (S : Finset (Space (n+1))) (w : Space (n+1) → BinaryWord m)
    (a : Space (n+1)) (D N : ℕ) (size : D+2*N<S.card)
    (eqcap : (S.filter (fun x => w x=w a)).card ≤ D) :
    ∃ b, N < (S.filter (fun x => onSide b (w a) (w x))).card := by
  let L := S.filter (fun x => onSide false (w a) (w x))
  let R := S.filter (fun x => onSide true (w a) (w x))
  let C := S.filter (fun x => w x=w a)
  have cover : S ⊆ (L∪R)∪C := by
    intro x hx
    rcases lt_trichotomy (w x) (w a) with lt|eq|gt
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,lt⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,eq⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,gt⟩))
  have count := (Finset.card_le_card cover).trans (card_union_le (L∪R) C)
  have pieces := card_union_le L R
  change C.card≤D at eqcap
  by_cases l : N<L.card
  · exact ⟨false,l⟩
  · exact ⟨true,by change N<R.card; omega⟩

/-- The unbalanced path supplies one side with enough columns, all of whose
height layers are small. Its complement lies beyond a separating hyperplane. -/
theorem comb_side_data {n m : ℕ} (S : Finset (Space (n+1))) (w : Space (n+1) → BinaryWord m)
    (z : BinaryWord m → ℝ) (D M k : ℕ) (sz : D+2*combThreshold D M k<S.card)
    (mono : StrictMono z) (last : ∀ x ∈ S, x (Fin.last n)=z (w x))
    (heights : ∀ r, (S.filter (fun x => x (Fin.last n)=r)).card ≤ D)
    (noFork : ∀ p : Prefix, (treeCell S w (p.child false)).card<M ∨
      (treeCell S w (p.child true)).card<M) (chords : SplitChord S w) :
    ∃ (T : Finset (Space (n+1))) (b : Bool) (rank : Space (n+1) → ℕ),
      combThreshold D M k < T.card ∧ T ⊆ S ∧
      (∀ r, (T.filter (fun x => rank x=r)).card ≤ M) ∧
      (∀ a ∈ T, ∀ v ∈ T, rank a < rank v → combZ n b a < combZ n b v) ∧
      CombChord (combX n) (combZ n b) T rank ∧
      ∀ A, CleanHole T A → CleanHole S A := by
  have ne := card_pos.mp (Nat.zero_lt_of_lt sz)
  obtain ⟨a,ha,anchor⟩ := height_tree_anchor S w M ne noFork
  have eqcap : (S.filter (fun x => w x=w a)).card ≤ D := by
    refine (Finset.card_le_card (t := S.filter (fun x => x (Fin.last n)=z (w a))) ?_).trans (heights _)
    intro x hx
    obtain ⟨hs,eq⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hs,(last x hs).trans (congrArg z eq)⟩
  obtain ⟨b,hs⟩ := big_side S w a D _ sz eqcap
  let T := S.filter (fun x => onSide b (w a) (w x))
  let rank := fun x => wordRank (w a) (w x)
  have sub : T ⊆ S := filter_subset ..
  have impl {x} (hx : x ∈ T) := (mem_filter.mp hx).2
  have spec {x} (hx : x ∈ T) := wordLayerSplit b (impl hx)
  refine ⟨T,b,rank,hs,sub,?_,?_,?_,?_⟩
  · intro r
    let U := T.filter (fun x => rank x=r)
    by_cases ne : U.Nonempty
    · obtain ⟨u,hu⟩ := ne
      obtain ⟨ut,ru⟩ := mem_filter.mp hu
      obtain ⟨p,pa,_,_,same⟩ := spec ut
      have small := anchor p (!b) pa
      simp only [Bool.not_not] at small
      refine (Finset.card_le_card (t:=treeCell S w (p.child b)) ?_).trans small.le
      intro v hv
      obtain ⟨vt,rv⟩ := mem_filter.mp hv
      exact mem_treeCell.mpr ⟨sub vt,same _ (impl vt) (rv.trans ru.symm)⟩
    · change U.card ≤ M
      simp [Finset.not_nonempty_iff_eq_empty.mp ne]
  · intro u ut v vt h
    obtain ⟨p,_,pv,earlier,_⟩ := spec vt
    have pu := earlier _ (impl ut) h
    cases b
    · change -(u (Fin.last n)) < -(v (Fin.last n))
      rw [neg_lt_neg_iff,last _ (sub vt),last _ (sub ut)]
      exact mono (tree_lo_lt_hi pv pu)
    · change u (Fin.last n) < v (Fin.last n)
      rw [last _ (sub vt),last _ (sub ut)]
      exact mono (tree_lo_lt_hi pu pv)
  · intro c ct u ut v vt cv uv
    obtain ⟨p,_,pv,earlier,_⟩ := spec vt
    exact chords p b c (mem_treeCell.mpr ⟨sub ct,earlier _ (impl ct) cv⟩) u
      (mem_treeCell.mpr ⟨sub ut,earlier _ (impl ut) uv⟩) v (mem_treeCell.mpr ⟨sub vt,pv⟩)
  · intro A clean
    obtain ⟨at',verts,empty⟩ := clean
    refine ⟨at'.trans sub,verts,?_⟩
    intro u us hull
    have inside : (A : Set (Space (n+1))) ⊆ (combZ n b) ⁻¹' Ioi (combZ n b a) :=
      fun x hx => (side_iff mono (last a ha) (last x (sub (at' hx)))).mp (impl (at' hx))
    have above := convexHull_min inside ((convex_Ioi _).linear_preimage (combZ n b).toLinearMap) hull
    exact empty u (mem_filter.mpr ⟨us,(side_iff mono (last a ha) (last u us)).mpr above⟩) hull

end
end ConvexHoles
