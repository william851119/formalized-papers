import CliquePowers.Ordered
import CliquePowers.EntropyBounds

namespace CliquePowers.Ordered
open Finset Real Entropy
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ} {F : Finset (Finset V)}

private theorem one_prefix (ne : Nonempty (Ordered F t)) (ht : 1≤t) :
    prefixH (law ne) tuple 1=nats (push (law ne) (fun w => tuple w ⟨0,by omega⟩)) := by
  apply nats_fibers
  intro w v
  rw [observed_eq_iff]
  constructor
  · exact fun h => h ⟨0,by omega⟩ (by simp)
  · intro h i hi
    exact (show i=(⟨0,by omega⟩:Fin t) from Fin.ext (by dsimp; omega)) ▸ h

theorem firstSize_le_card (ne : Nonempty (Ordered F t)) (ht : 1≤t) :
    size ne ⟨0,by omega⟩ ≤ Fintype.card V := by
  let P := push (law ne) (fun w => tuple w ⟨0,by omega⟩)
  have npos : (0:ℝ)<(support P).card := Nat.cast_pos.mpr (card_pos.mpr (support_nonempty P))
  have cap := Real.exp_le_exp.mpr (support_bound P).1
  rw [exp_log npos] at cap
  change exp (stepH _ _ _) ≤ _
  rw [stepH_eq]
  simpa only [prefixH_zero,sub_zero,one_prefix ne ht] using
    cap.trans (Nat.cast_le.mpr (Finset.card_le_univ (support P)))

private theorem two_prefix (ne : Nonempty (Ordered F t)) (ht : 2≤t) :
    prefixH (law ne) tuple 2=nats (push (law ne)
      (fun w => (tuple w ⟨0,by omega⟩,tuple w ⟨1,by omega⟩))) := by
  apply nats_fibers
  intro w v
  rw [observed_eq_iff,Prod.mk.injEq]
  constructor
  · exact fun h => ⟨h ⟨0,by omega⟩ (by simp),h ⟨1,by omega⟩ (by simp)⟩
  · rintro ⟨a,b⟩ i hi
    rcases (show i.val=0 ∨ i.val=1 by omega) with h|h
    · exact (show i=(⟨0,by omega⟩:Fin t) from Fin.ext h) ▸ a
    · exact (show i=(⟨1,by omega⟩:Fin t) from Fin.ext h) ▸ b

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem clique_uniform : Uniform (G.cliqueFinset t) t :=
  fun _ hs => (SimpleGraph.mem_cliqueFinset_iff.mp hs).card_eq

private theorem first_adj (ht : 2≤t) (w : Ordered (G.cliqueFinset t) t) :
    G.Adj (tuple w ⟨0,by omega⟩) (tuple w ⟨1,by omega⟩) := by
  apply (SimpleGraph.mem_cliqueFinset_iff.mp w.1.property).isClique
    (w.2 ⟨0,by omega⟩).property (w.2 ⟨1,by omega⟩).property
  exact (tuple_injective w).ne (by intro e; have := congrArg Fin.val e; simp at this)

/-- Claim 2. Given the first vertex, the second vertex lies in its neighborhood. -/
theorem claim2 (ne : Nonempty (Ordered (G.cliqueFinset t) t)) (ht : 2≤t) (p : ℝ) (hp : 0<p) :
    prefixH (law ne) tuple 1+p*(prefixH (law ne) tuple 2-prefixH (law ne) tuple 1) ≤
      log (degreePower G p) := by
  have h := power_fiber (law ne) (fun w => tuple w ⟨0,by omega⟩) (fun w => tuple w ⟨1,by omega⟩)
    (fun v => G.neighborFinset v) (fun w _ => (G.mem_neighborFinset _ _).mpr (first_adj G ht w)) p hp
  rw [one_prefix ne (by omega),two_prefix ne ht]
  exact h

/-- Exponentiated Claim 2 in the coordinates of Claims 1 and 3. -/
theorem graph_entropy_power (ne : Nonempty (Ordered (G.cliqueFinset t) t)) (ht : 2≤t)
    (p : ℝ) (hp : 0<p) :
    size ne ⟨0,by omega⟩ * (size ne ⟨1,by omega⟩)^p ≤ degreePower G p := by
  let w := Classical.choice ne
  let v := tuple w ⟨0,by omega⟩
  have positive : 0<(G.degree v:ℝ) := Nat.cast_pos.mpr (card_pos.mpr
    ⟨_,(G.mem_neighborFinset _ _).mpr (first_adj G ht w)⟩)
  have pos : 0<degreePower G p := (rpow_pos_of_pos positive p).trans_le
    (Finset.single_le_sum (s:=univ) (f:=fun x => (G.degree x:ℝ)^p)
      (fun x _ => rpow_nonneg (Nat.cast_nonneg _) _) (mem_univ v))
  have h := exp_le_exp.mpr (claim2 G ne ht p hp)
  rw [exp_log pos,exp_add,mul_comm p,exp_mul] at h
  simpa only [size,stepH_eq,prefixH_zero,sub_zero] using h

end
end CliquePowers.Ordered
