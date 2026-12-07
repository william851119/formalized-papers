import ConvexHoles.ChartHole.SourceEnds
import ConvexHoles.ChartHole.CombReduction
import ConvexHoles.ChartHole.ChartSplit
import ConvexHoles.ChartHole.GridForkVerified
import ConvexHoles.Questions

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- The fiber bound times the preceding threshold guarantees enough distinct
projections in a large child of a height-prefix fork. -/
def chartChildNeed (D previous : ℕ) : ℕ := D*previous+D+1

/-- Threshold at the stage retaining the first k+1 coordinates. -/
def chartNeed (D : ℕ) : ℕ → ℕ
  | 0 => 2
  | k+1 => 2*D + 1 + (D + 2*combThreshold D (chartChildNeed D (chartNeed D k)) (2^(k+2))) + 1

private theorem fiberBound_subset {n D : ℕ} {S T : Finset (Space n)}
    (fib : FiberBound S D) (sub : T ⊆ S) : FiberBound T D :=
  fun i t => (Finset.card_le_card (filter_subset_filter _ sub)).trans (fib i t)

private theorem chart_split_chord {d m k : ℕ} (fit : k+1≤d) (hm : 2≤m)
    (S : Finset (Space ((k+1)+1))) (sub : S ⊆ chartBox d m (k+1)) :
    SplitChord S (chartWord d m (k+1)) := by
  intro p b a ha u hu v hv s hs h1 eq ne_
  let data := chartSplitData fit hm S sub p
  cases b
  · exact data.chord false ha hu hv s hs h1 eq ne_
  · exact data.chord true ha hu hv s hs h1 eq ne_

/-- At every stage, bounded coordinate fibers suffice for a clean hole of the
claimed exponential size. The same fiber bound passes to the child projections. -/
theorem stage_clean {d m : ℕ} (D k : ℕ) (fit : k≤d) (hm : 2≤m)
    (S : Finset (Space (k+1))) (sub : S ⊆ chartBox d m k) (fib : FiberBound S D)
    (large : chartNeed D k ≤ S.card) :
    ∃ A, A.card=2^(k+1) ∧ CleanHole S A := by
  induction k with
  | zero => exact one_dimensional_clean_hole S large
  | succ k ih =>
    let w := chartWord d m (k+1)
    let z := ordinate d m (k+1)
    let M := chartChildNeed D (chartNeed D k)
    let X (p : Prefix) (b : Bool) := treeCell S w (p.child b)
    have values (x) (hx : x ∈ S) : x (Fin.last (k+1))=z (w x) := chartHeight_eq fit (sub hx)
    have mono : StrictMono z := ordinate_strictMono ..
    by_cases fork : ∃ p : Prefix, M≤(X p false).card ∧ M≤(X p true).card
    · obtain ⟨p,left,right⟩ := fork
      have recurse (b : Bool) (count : M ≤ (X p b).card) :
          ∃ A, A.card=2^(k+1) ∧ CleanHole ((X p b).image (dropHeight (k+1))) A := by
        have incl : X p b ⊆ S := filter_subset ..
        have fb := fiberBound_subset fib incl
        have proj := card_le_mul_dropHeight (Nat.zero_lt_succ k) fb
        have enough : chartNeed D k ≤ ((X p b).image (dropHeight (k+1))).card := by
          by_contra! small
          have lim := Nat.mul_le_mul_left D small.le
          change D*chartNeed D k+D+1≤(X p b).card at count
          have impossible := count.trans (proj.trans lim)
          omega
        apply ih (by omega) _ _ fb.dropHeight enough
        intro y hy
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
        exact chart_drop_box (sub (incl ha))
      obtain ⟨A,hA,cA⟩ := recurse false left
      obtain ⟨B,hB,cB⟩ := recurse true right
      obtain ⟨C,hC,cC⟩ := splitData_glue (chartSplitData fit hm S sub p) (chartCell_disjoint S w p) cA cB
      have mpos : 0<M := Nat.zero_lt_succ _
      obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le mpos left)
      have len := (mem_treeCell.mp hx).2.1
      change p.len+1 ≤ m at len
      exact ⟨C,by rw [hC,hA,hB,pow_succ (2:ℕ) (k+1)]; omega,
        clean_from_fork S w z mono values p (by omega) cC⟩
    · have nf (p : Prefix) : (X p false).card<M ∨ (X p true).card<M := by
        by_contra! both
        exact fork ⟨p,both⟩
      have size : D+2*combThreshold D M (2^(k+2))<S.card := by
        change 2*D+1+(D+2*combThreshold D M (2^(k+2)))+1 ≤ S.card at large
        omega
      exact nogood_split_clean S w z D M _ (Nat.two_pow_pos _) size mono values
        (fib 0) (fib (Fin.last _)) nf (chart_split_chord fit hm S sub)

/-- The general-position reading of the first remark of Section 3, in the
paper's binary chart and with emptiness tested against the entire input. -/
theorem generalPositionChartHole_verified (d : ℕ) : generalPositionChartHole d := by
  let D := d+1
  refine ⟨max (2*D+1) (chartNeed D d),?_⟩
  intro m Y large gp
  let S := Y.image (hortonPoint d m)
  have size : S.card=Y.card := card_image_of_injective _ (hortonPoint_injective ..)
  have enough : chartNeed D d≤S.card := size ▸ (le_max_right ..).trans large
  have more : 2*D<S.card := size ▸ (le_max_left ..).trans large
  have sub : S ⊆ chartBox d m d := image_subset_image (subset_univ Y)
  have fib : FiberBound S D := generalPosition_fiberBound gp
  have hm : 2≤m := by
    by_contra! small
    have proj : S.image (fun x => x (Fin.last d)) ⊆ chartRange d m d := by
      intro r hr
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
      exact ((chartBox_iff (le_refl d) x).mp (sub hx)) (Fin.last d)
    have wordBound : 2^m≤2^1 := Nat.pow_le_pow_right (by decide) (show m≤1 by omega)
    have cap : (chartRange d m d).card ≤ 2 := by
      refine (card_image_le (s:=univ) (f:=ordinate d m d)).trans ?_
      simpa using wordBound
    exact more.not_ge (card_le_two_mul_of_two_heights fib ((Finset.card_le_card proj).trans cap))
  obtain ⟨A,hA,hole⟩ := stage_clean D d le_rfl hm S sub fib enough
  exact ⟨A,hA,cleanHole_isHole hole⟩

end
end ConvexHoles
