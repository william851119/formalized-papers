import EdgeInducibility.HostFamilies
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Logic.Equiv.Fin.Rotate

namespace EdgeInducibility
open Finset SimpleGraph Real Filter
open scoped Classical Topology
noncomputable section

private theorem rotate_ne {k : ℕ} (hk : 2≤k) (v : Fin k) : v≠finRotate k v := by
  letI : NeZero k := ⟨by omega⟩
  have one : (1:Fin k)≠0 := by
    intro h
    have := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 1<k by omega)] at this
  rw [finRotate_apply]
  simpa using one.symm

theorem fractional_clique {k : ℕ} (hk : 2≤k) : fractionalNumber (completeGraph (Fin k))=k/2 := by
  let G := completeGraph (Fin k)
  obtain ⟨x,valid,optimal⟩ := fractional_attained G
  apply le_antisymm
  · have h := sum_le_sum (s:=univ) (fun v _ => valid.2 v (finRotate k v) (rotate_ne hk v))
    rw [sum_add_distrib,Equiv.sum_comp (finRotate k) x] at h
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
    linarith
  · have h := fractional_sum_le G (fun _ => (1/2:ℝ)) ⟨fun _ => by norm_num,fun _ _ _ => by norm_num⟩
    simpa [G,div_eq_mul_inv] using h

private theorem clique_count (k n : ℕ) :
    n.descFactorial k≤labelled (completeGraph (Fin k)) (completeGraph (Fin n)) := by
  let e : (Fin k ↪ Fin n) ↪ (completeGraph (Fin k) ↪g completeGraph (Fin n)) :=
    ⟨SimpleGraph.Embedding.completeGraph,fun f g eq =>
      Function.Embedding.ext fun i => congrArg (fun h : completeGraph (Fin k) ↪g completeGraph (Fin n) => h i) eq⟩
  simpa [labelled,Fintype.card_embedding_eq] using Fintype.card_le_of_embedding e

private theorem clique_edges (n : ℕ) : (completeGraph (Fin n)).edgeFinset.card=n.choose 2 := by
  simpa using card_edgeFinset_top_eq_card_choose_two (V:=Fin n)

/-- Section 5.1. Complete host graphs attain edge inducibility one for every
clique on at least two vertices. -/
theorem clique_density {k : ℕ} (hk : 2≤k) : edgeInducibility (completeGraph (Fin k))=1 := by
  let G := completeGraph (Fin k)
  have nodes (v : Fin k) : ∃ u,G.Adj v u := ⟨_,rotate_ne hk v⟩
  apply le_antisymm (corollary2_9 G nodes).2
  have large : Tendsto (fun n : ℕ => n.choose 2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b+2)] with n hn
    calc
      b ≤ (b+2).choose 2 := by rw [Nat.choose_two_right]; exact (Nat.le_div_iff_mul_le (by decide)).mpr (by simp; nlinarith)
      _ ≤ _ := Nat.choose_le_choose 2 hn
  apply host_sequence_lower G nodes _ large _ (descFactorial_ratio k)
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have positive : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  have base : 0<2*(n.choose 2:ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.choose_pos hn))
  have size : 2*(n.choose 2:ℝ) ≤ (n:ℝ)^2 := by rw [Nat.cast_choose_two]; nlinarith
  have denom : (2*(n.choose 2:ℝ))^((k:ℝ)/2) ≤ (n:ℝ)^k := by
    calc
      _ ≤ ((n:ℝ)^2)^((k:ℝ)/2) := rpow_le_rpow base.le size (by positivity)
      _ = (n:ℝ)^((2:ℝ)*((k:ℝ)/2)) := by rw [rpow_mul positive.le]; norm_num
      _ = _ := by rw [show (2:ℝ)*((k:ℝ)/2)=k by ring,rpow_natCast]
  have count := (Nat.cast_le.mpr (clique_count k n) : (n.descFactorial k:ℝ) ≤ labelled G (completeGraph (Fin n)))
  have bnd := count.trans (host_lower G _ nodes)
  rw [←clique_edges n] at ⊢
  have denom' : (2*((completeGraph (Fin n)).edgeFinset.card:ℝ))^((k:ℝ)/2)≤(n:ℝ)^k :=
    (clique_edges n).symm ▸ denom
  rw [show fractionalNumber G=k/2 from fractional_clique hk]
  apply div_le_div₀ (by positivity) _ (rpow_pos_of_pos ((clique_edges n).symm ▸ base) _) denom'
  convert! bnd using 1
  congr!

end
end EdgeInducibility
