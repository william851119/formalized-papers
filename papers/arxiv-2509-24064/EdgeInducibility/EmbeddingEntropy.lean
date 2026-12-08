import EdgeInducibility.Fractional
import EdgeInducibility.Entropy
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace EdgeInducibility
open Finset SimpleGraph CliquePowers.Entropy Real
open scoped Classical
noncomputable section
variable {V W Ω : Type*} [Fintype V] [Fintype W] [Fintype Ω]

private theorem step_pair {n : ℕ} (P : Law Ω) (X : Ω → Fin n → W) (i j : Fin n) (lt : i<j) :
    stepH P X i + stepH P X j ≤ nats (push P (fun a => (X a i,X a j))) := by
  have first := (EntropyTuran.proposition3_6 P (fun a => X a i) (fun a => observed (X a) i.val)
    (fun _ => ())).1
  have hpos := log_pos (by norm_num : (1:ℝ)<2)
  have first' : stepH P X i≤nats (push P (fun a => X a i)) :=
    (div_le_div_iff_of_pos_right hpos).mp first
  have second : stepH P X j≤given P (fun a => X a j) (fun a => X a i) :=
    KKEntropy.given_finer P _ _ _ fun a b h => (observed_eq_iff ..).mp h i lt
  unfold given at second
  linarith

private theorem entropy_le_card {A : Type*} [Fintype A] (P : Law A) : nats P≤log (Fintype.card A) :=
  (support_bound P).1.trans (log_le_log (Nat.cast_pos.mpr (card_pos.mpr (support_nonempty P)))
    (Nat.cast_le.mpr (card_le_univ _)))

/-- With an ordering of the pattern vertices, the entropy gains of an
embedding at the endpoints of an edge sum to at most the log number of darts. -/
theorem embedding_entropy_bound (G : SimpleGraph V) (H : SimpleGraph W)
    (noIsolates : ∀ v,∃ u,G.Adj v u) (edges : 0<H.edgeFinset.card) :
    (H.labelledCopyCount G:ℝ) ≤ (2*(H.edgeFinset.card:ℝ))^(fractionalNumber G) := by
  by_cases nonempty : Nonempty (G.Copy H)
  · letI := nonempty
    let e := Fintype.equivFin V
    let P := uniform (univ : Finset (G.Copy H)) univ_nonempty
    let X (a : G.Copy H) (i : Fin (Fintype.card V)) := a (e.symm i)
    let gain (v : V) := stepH P X (e v)
    let L := log (2*(H.edgeFinset.card:ℝ))
    have hL : 0<L := log_pos (by
      have : (1:ℝ)≤H.edgeFinset.card := by exact_mod_cast edges
      linarith)
    have nonneg (v : V) : 0≤gain v := given_nonneg ..
    have ordered (v u : V) (adj : G.Adj v u) (lt : e v<e u) : gain v+gain u≤L := by
      let d (a : G.Copy H) : H.Dart := ⟨(a v,a u),a.toHom.map_rel adj⟩
      have pair := step_pair P X (e v) (e u) lt
      simp only [X,Equiv.symm_apply_apply] at pair
      have eq := nats_fibers P (fun a : G.Copy H => (a v,a u)) d
        (fun a b => (Dart.ext_iff (d a) (d b)).symm)
      rw [eq] at pair
      have cap := entropy_le_card (push P d)
      rw [H.dart_card_eq_twice_card_edges,Nat.cast_mul,Nat.cast_ofNat] at cap
      exact pair.trans cap
    have edge (v u : V) (adj : G.Adj v u) : gain v+gain u≤L := by
      rcases lt_or_gt_of_ne (e.injective.ne adj.ne) with h|h
      · exact ordered v u adj h
      · simpa only [add_comm] using ordered u v adj.symm h
    have valid : FractionalIndependent G (fun v => gain v/L) := by
      constructor
      · intro v
        obtain ⟨u,adj⟩ := noIsolates v
        exact ⟨div_nonneg (nonneg v) hL.le,(div_le_one hL).mpr (by linarith [edge v u adj, nonneg u])⟩
      · intro v u adj
        rw [←add_div,div_le_one hL]
        exact edge v u adj
    have bound := fractional_sum_le G _ valid
    simp only [div_eq_mul_inv,←sum_mul] at bound
    have total : ∑ v,gain v=nats P := by
      rw [show (∑ v,gain v)=∑ i,stepH P X i from e.sum_comp (stepH P X)]
      have chain := proposition6 P X
      simp only [bits,div_eq_mul_inv,←sum_mul] at chain
      have inj : Function.Injective X := by
        intro a b eq
        apply Copy.ext
        intro v
        simpa [X] using congrFun eq (e v)
      rw [nats_push_inj P X inj] at chain
      exact (mul_right_cancel₀ (inv_ne_zero (log_pos (by norm_num : (1:ℝ)<2)).ne') chain).symm
    rw [total,←div_eq_mul_inv] at bound
    have hn : nats P=log (Fintype.card (G.Copy H)) := by
      simp [nats,P,uniform_mass,term,Real.log_inv,(Nat.cast_pos.mpr Fintype.card_pos : (0:ℝ)<Fintype.card (G.Copy H)).ne']
    rw [hn] at bound
    have expBound := exp_le_exp.mpr ((div_le_iff₀ hL).mp bound)
    rw [exp_log (Nat.cast_pos.mpr Fintype.card_pos)] at expBound
    rw [rpow_def_of_pos (by positivity),mul_comm]
    exact expBound
  · haveI := not_nonempty_iff.mp nonempty
    simpa [labelledCopyCount] using Real.rpow_nonneg (by positivity : (0:ℝ)≤2*H.edgeFinset.card) (fractionalNumber G)

end
end EdgeInducibility
