import ColorfulKK.TriangleDeficit
import ColorfulKK.ObservedColors

namespace ColorfulKK.Triangle
open CliquePowers CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r) (P : Law (Ω G))

theorem given_edge_color : given P (G.vertex 1) (fun a=>(G.vertex 0 a,G.edgeColor 0 1 a))=
    h2 G P-given P (G.edgeColor 0 1) (G.vertex 0) := by
  have eq := nats_fibers P (fun a=>((G.vertex 0 a,G.edgeColor 0 1 a),G.vertex 1 a)) (G.pair 0 1) (by
    intro a b
    simp only [Graph.pair,Prod.mk.injEq,Graph.edgeColor]
    exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,congrArg₂ G.color h.1 h.2⟩,h.2⟩⟩)
  unfold h2 given
  rw [eq]
  change _-_ = (nats (push P (G.pair 0 1))-_)-(_-_)
  ring

/-- Conditional color deficits in Lemma 6.5(d,e). -/
theorem lemma6_5de (hr : 3≤r) (sym : G.Symmetric P) :
    log ((r:ℝ)-2)-4*((r:ℝ)-2)*((r:ℝ)-1)*slack G P≤given (extension G P 1) (freshOne G) Prod.fst ∧
    log (((r:ℝ)-2)*((r:ℝ)-1))-4*((r:ℝ)-2)*((r:ℝ)-1)*slack G P≤given (extension G P 2) (freshTwo G) Prod.fst := by
  have castR : (3:ℝ)≤r := by exact_mod_cast hr
  have q : 1≤(r:ℝ)-2 := by linarith
  by_cases small : slack G P≤1/2
  · have eq := profile_slack G P hr sym
    have b := (profile G P hr sym).palette q (eq ▸ small)
    rw [freshOne_entropy G P sym,freshTwo_entropy G P sym,←eq]
    simpa only [profile,show (r:ℝ)-2+1=r-1 by ring] using b
  · have a := log_le_sub_one_of_pos (by linarith : 0<(r:ℝ)-2)
    have b := log_le_sub_one_of_pos (mul_pos (by linarith : 0<(r:ℝ)-2) (by linarith : 0<(r:ℝ)-1))
    have c := mul_le_mul_of_nonneg_left (le_of_not_ge small) (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) (by linarith : 0≤(r:ℝ)-2)) (by linarith : 0≤(r:ℝ)-1))
    have d := mul_le_mul_of_nonneg_left (show 1≤(r:ℝ)-1 by linarith) (show 0≤(r:ℝ)-2 by linarith)
    constructor <;> apply le_trans _ (given_nonneg ..) <;> nlinarith

/-- Lemma 6.5(f,g), for the actual edge color and the second extension. -/
theorem lemma6_5fg (hr : 3≤r) (sym : G.Symmetric P) :
    log r-4*((r:ℝ)-1)*slack G P≤given P (G.edgeColor 0 1) (G.vertex 0) ∧
    given P (G.vertex 1) (fun a=>(G.vertex 0 a,G.edgeColor 0 1 a))-
      (4*((r:ℝ)-1)+1)*slack G P≤nats (extension G P 1)-nats P := by
  have castR : (3:ℝ)≤r := by exact_mod_cast hr
  have q : 1≤(r:ℝ)-2 := by linarith
  let D := profile G P hr sym
  let c := given P (G.edgeColor 0 1) (G.vertex 0)
  have eq : D.deficit=slack G P := profile_slack ..
  have low : log r-4*((r:ℝ)-1)*slack G P≤c := by
    by_cases small : slack G P≤1/2
    · have b := (D.marginal_color q (eq ▸ small) c (graph_color_power G P sym)).1
      rw [sub_add_cancel,show (r:ℝ)-2+1=r-1 by ring,eq] at b
      exact b
    · have lg := log_le_sub_one_of_pos (by linarith : 0<(r:ℝ))
      have cost := mul_le_mul_of_nonneg_left (le_of_not_ge small) (show 0≤4*((r:ℝ)-1) by linarith)
      have nn : 0≤c := given_nonneg ..
      nlinarith
  refine ⟨low,?_⟩
  have h := (D.lower q).2
  change h2 G P+log (((r:ℝ)-2+1)/((r:ℝ)-2+2))-D.deficit≤h3 G P at h
  rw [sub_add_cancel,show (r:ℝ)-2+1=r-1 by ring,log_div (by linarith) (by linarith),eq] at h
  have up := colorInfo_one G P
  rw [Nat.cast_sub (show 1≤r by omega),Nat.cast_one] at up
  rw [given_edge_color,extension_entropy G sym]
  dsimp only [c] at low
  linarith

end
end ColorfulKK.Triangle
