import EntropyTuran.GraphDensity
import Mathlib.Combinatorics.SimpleGraph.Extremal.TuranDensity

namespace EntropyTuran
open Finset SimpleGraph Filter
open scoped BigOperators Topology

noncomputable section

private abbrev balanced (r m : ℕ) := completeMultipartiteGraph (fun _ : Fin r => Fin m)

private theorem balanced_degree (r m : ℕ) (v : Σ _ : Fin r, Fin m) :
    (balanced r m).degree v = (r-1)*m := by
  let e : (balanced r m).neighborSet v ≃ ({j : Fin r // v.1 ≠ j} × Fin m) :=
    { toFun := fun x => (⟨x.1.1, x.2⟩,x.1.2)
      invFun := fun x => ⟨⟨x.1.1,x.2⟩,x.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_congr e, Fintype.card_prod]
  simp [Ne, Fintype.card_subtype_compl]

private theorem balanced_twice_edges (r m : ℕ) :
    2 * (balanced r m).edgeFinset.card = (r*m)*((r-1)*m) := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  simp [balanced_degree, Fintype.card_sigma]

private abbrev cliquePattern (r : ℕ) := (⊤ : SimpleGraph (Fin (r+1)))

/-- For multiples of r, the sample bound is attained by r equal independent parts. -/
theorem extremal_multiple {r m : ℕ} (hr : 0 < r) (hm : 0 < m) :
    2 * (extremalNumber (r*m) (cliquePattern r) : ℝ) / (r*m : ℝ)^2 = 1-1/r := by
  let V := Σ _ : Fin r, Fin m
  have card : Fintype.card V = r*m := by simp [V,Fintype.card_sigma]
  have size : 0 < Fintype.card V := card ▸ Nat.mul_pos hr hm
  haveI : Nonempty V := Fintype.card_pos_iff.mp size
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have fc (G : SimpleGraph V) : (cliquePattern r).Free G ↔ G.CliqueFree (r+1) := by
    simpa [cliquePattern] using (cliqueFree_iff_top_free (G:=G) (β:=Fin (r+1))).symm
  have pos : (0:ℝ) < (r*m : ℝ)^2 := by positivity
  have rat : (0:ℝ) ≤ 1-1/r := sub_nonneg.mpr ((div_le_one hr').mpr (by exact_mod_cast hr))
  apply le_antisymm
  · rw [div_le_iff₀ pos]
    have h : (extremalNumber (Fintype.card V) (cliquePattern r) : ℝ) ≤
        (1-1/r)*(r*m : ℝ)^2/2 := by
      apply (extremalNumber_le_iff_of_nonneg (cliquePattern r) (by positivity)).mpr
      intro G _ free
      have hu := graph_density_upper G hr ((fc G).mp free)
      rw [card,Nat.cast_mul,div_le_iff₀ pos] at hu
      linarith
    rw [card] at h
    linarith
  · have free : (balanced r m).CliqueFree (r+1) :=
      cliqueFree_completeMultipartiteGraph _ (by simp)
    have low := card_edgeFinset_le_extremalNumber ((fc (balanced r m)).mpr free)
    rw [card] at low
    have low' : ((balanced r m).edgeFinset.card:ℝ) ≤ extremalNumber (r*m) (cliquePattern r) := by exact_mod_cast low
    have edges : 2*((balanced r m).edgeFinset.card:ℝ) = (r*m : ℝ)*((r-1 : ℝ)*m) := by
      have h := congrArg (fun x : ℕ => (x:ℝ)) (balanced_twice_edges r m)
      simpa only [Nat.cast_mul,Nat.cast_sub hr,Nat.cast_one,Nat.cast_ofNat] using h
    rw [le_div_iff₀ pos]
    calc
      _ = 2 * ((balanced r m).edgeFinset.card : ℝ) := by rw [edges]; field_simp
      _ ≤ _ := by linarith

private theorem normalized_extremal_limit {W : Type*} (H : SimpleGraph W) :
    Tendsto (fun n : ℕ => 2*(extremalNumber n H : ℝ)/(n:ℝ)^2) atTop (𝓝 (turanDensity H)) := by
  have factor : Tendsto (fun n : ℕ => 1-1/(n:ℝ)) atTop (𝓝 (1:ℝ)) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
  have lim := (tendsto_turanDensity H).mul factor
  rw [mul_one] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have n1 : (1:ℝ) < n := by exact_mod_cast hn
  have n0 : (n:ℝ) ≠ 0 := by linarith
  have pred : (n:ℝ)-1 ≠ 0 := by linarith
  rw [Nat.cast_choose_two]
  field_simp

/-- Theorem 1.1. The Turán density of the (r+1)-clique is 1−1/r. -/
theorem theorem1_1 {r : ℕ} (hr : 0 < r) :
    turanDensity (⊤ : SimpleGraph (Fin (r+1))) = 1-1/(r:ℝ) := by
  have grow : Tendsto (fun m : ℕ => r*m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m hr) tendsto_id
  have along := (normalized_extremal_limit (cliquePattern r)).comp grow
  apply tendsto_nhds_unique along
  apply (tendsto_const_nhds (x := 1-1/(r:ℝ))).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  simpa [Function.comp_def,Nat.cast_mul] using (extremal_multiple hr hm).symm

end
end EntropyTuran
