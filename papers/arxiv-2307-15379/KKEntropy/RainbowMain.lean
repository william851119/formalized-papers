import KKEntropy.RainbowEndpoint
import KKEntropy.RainbowIdentities

namespace KKEntropy.Rainbow
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Claim 3.2 in the probability form used to cancel the green-endpoint entropy. -/
theorem claim3_2 (C : Coloring V) (ne : 0<(triangles C).card) {v : V}
    (pv : 0<(rootLaw C ne).mass v) :
    edgeProb C v * crossProb C v ≤ (rooted C v:ℝ)/((rooted C v:ℝ)+neighborMean C v) := by
  let q : ℝ := rooted C v
  let g : ℝ := (neighbors C 1 v).card
  let b : ℝ := (neighbors C 2 v).card
  let r : ℝ := (edges C 0).card
  let a : ℝ := ∑ x∈neighbors C 1 v,(rooted C x:ℝ)
  have gp : 0<g := Nat.cast_pos.mpr (root_neighbors pv).1
  have bp : 0<b := Nat.cast_pos.mpr (root_neighbors pv).2
  have rp : 0<r := Nat.cast_pos.mpr (red_nonempty C ne)
  have qp : 0<q := Nat.cast_pos.mpr (root_positive pv)
  have ap : 0≤a := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have raw : q*(g*q+a)≤r*g^2*b := by
    dsimp only [q,g,a,r,b]
    exact_mod_cast claim3_2_count C v
  have lower : q*(q+a/g) ≤ r*(g*b) := by
    apply le_of_mul_le_mul_left (a:=g) _ gp
    calc
      g*(q*(q+a/g)) = q*(g*q+a) := by field_simp
      _ ≤ r*g^2*b := raw
      _ = g*(r*(g*b)) := by ring
  change q/r*(q/(g*b))≤q/(q+a/g)
  rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos rp (mul_pos gp bp)) (add_pos_of_pos_of_nonneg qp (div_nonneg ap gp.le))]
  nlinarith [mul_le_mul_of_nonneg_left lower qp.le]

set_option maxHeartbeats 800000 in
theorem log_bound (C : Coloring V) (ne : 0<(triangles C).card) :
    2*log (triangles C).card ≤ log 2+log (edges C 0).card+log (edges C 1).card+log (edges C 2).card := by
  let P := rootLaw C ne
  let g (v : V) (p : 0<P.mass v) := (root_neighbors p).1
  let b (v : V) (p : 0<P.mass v) := (root_neighbors p).2
  have logLocal (v : V) (pv : 0<P.mass v) :
      log (edgeProb C v)+log (crossProb C v)+(log ((rooted C v:ℝ)+neighborMean C v)-log (rooted C v))≤0 := by
    have gp : (0:ℝ)<(neighbors C 1 v).card := Nat.cast_pos.mpr (g v pv)
    have bp : (0:ℝ)<(neighbors C 2 v).card := Nat.cast_pos.mpr (b v pv)
    have rp : (0:ℝ)<(edges C 0).card := Nat.cast_pos.mpr (red_nonempty C ne)
    have qp : (0:ℝ)<rooted C v := Nat.cast_pos.mpr (root_positive pv)
    have ee : 0<edgeProb C v := div_pos qp rp
    have cc : 0<crossProb C v := div_pos qp (mul_pos gp bp)
    have mm : 0≤neighborMean C v := div_nonneg (sum_nonneg (fun _ _ => Nat.cast_nonneg _)) gp.le
    have cap := log_le_log (mul_pos ee cc) (claim3_2 C ne pv)
    rw [log_mul ee.ne' cc.ne',log_div qp.ne' (add_pos_of_pos_of_nonneg qp mm).ne'] at cap
    linarith
  have cancel : mean P (fun v => log (edgeProb C v)) + mean P (fun v => log (crossProb C v)) +
      mean P (fun v => log ((rooted C v:ℝ)+neighborMean C v)-log (rooted C v))≤0 := by
    simp only [mean,←sum_add_distrib]
    apply sum_nonpos
    intro v _
    rw [←mul_add,←mul_add]
    rcases (P.nonneg v).eq_or_lt with z|pos
    · simp [←z]
    · exact mul_nonpos_of_nonneg_of_nonpos pos.le (logLocal _ pos)
  have endpoint := equation3_7 C ne
  change rootGivenEdge C 1 P g ≤ mean P _ at endpoint
  have id := equation3_6 C ne
  change 2*log (triangles C).card-log (edges C 0).card-nats (edgeLaw C 1 P g)-nats (edgeLaw C 2 P b) =
    mean P _+mean P _+rootGivenEdge C 1 P g+rootGivenEdge C 2 P b at id
  linarith [rootGivenEdge_le_two C 2 P b,edge_nats_le C 1 P g,edge_nats_le C 2 P b]

/-- Theorem 1.1, with unordered triangles and edges and the proof in Section 3.1. -/
theorem theorem1_1 (C : Coloring V) : (triangles C).card^2 ≤
    2*(edges C 0).card*(edges C 1).card*(edges C 2).card := by
  by_cases ne : 0<(triangles C).card
  · obtain ⟨X,hX⟩ := card_pos.mp ne
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hX
    obtain ⟨e,he,_⟩ := mem_image.mp hv
    obtain ⟨p,hp,_⟩ := mem_image.mp he
    have ⟨gg,bb⟩ := mem_product.mp (mem_filter.mp hp).1
    have edge_pos (c : Fin 3) (u : V) (h : u∈neighbors C c v) : (0:ℝ)<(edges C c).card := by
      have ⟨uv,col⟩ := (mem_neighbors ..).mp h
      exact Nat.cast_pos.mpr (card_pos.mpr ⟨{v,u},(mem_edges ..).mpr ⟨by simp [uv.symm],col⟩⟩)
    have log := log_bound C ne
    have zt := (Nat.cast_pos.mpr ne : (0:ℝ)<_).ne'
    have zr := (Nat.cast_pos.mpr (red_nonempty C ne) : (0:ℝ)<_).ne'
    have zg := (edge_pos 1 p.1 gg).ne'
    have zb := (edge_pos 2 p.2 bb).ne'
    have a := exp_le_exp.mpr log
    rw [show 2*Real.log (triangles C).card=Real.log (((triangles C).card:ℝ)^2) by rw [log_pow]; norm_num,
      exp_log (by positivity)] at a
    simp only [exp_add,exp_log (by norm_num : (0:ℝ)<2),exp_log (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm zr)),
      exp_log (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm zg)),exp_log (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm zb))] at a
    exact_mod_cast a
  · simp [Nat.eq_zero_of_not_pos ne]

end
end KKEntropy.Rainbow
