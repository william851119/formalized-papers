import KKEntropy.HigherFaces
import KKEntropy.Monotone
import CliquePowers.EntropyBounds

namespace KKEntropy.Higher
open Finset Real CliquePowers Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (C : Coloring V (k+1))

private def byColor (S : cliques C) : Ordered (cliques C) (k+1) := ⟨S,labels C S.property⟩

private theorem color_omitted (S : cliques C) (j : Fin (k+1)) :
    (omitFace C (byColor C S) j).1=j := (labels C S.property).symm_apply_apply j

/-- The first application of Shearer's inequality in §3.2 orders each simplex
by its facet colors. Each deleted ordered tuple then has a known color. -/
theorem color_order_count (hk : 0<k) :
    ((cliques C).card:ℝ)^k ≤ (k.factorial:ℝ)^(k+1)*∏ i : Fin (k+1),((edges C i).card:ℝ) := by
  classical
  by_cases ne : (cliques C).Nonempty
  · let P := push (draw _ ne) (byColor C)
    have full : nats (push P Ordered.tuple)=log (cliques C).card := by
      rw [nats_push_inj _ _ Ordered.tuple_distinguishes]
      exact (nats_push_inj _ _ (fun a b eq => congrArg Sigma.fst eq)).trans (draw_nats ..)
    have bound (j : Fin (k+1)) : restrictedH P Ordered.tuple (univ.erase j) ≤
        log k.factorial + log (edges C j).card := by
      rw [omit_entropy]
      let Q := push P (fun w => omitFace C w j)
      let x : Ordered (edges C j) k → Face C := fun a => ⟨j,a⟩
      have sub : support Q ⊆ univ.image x := by
        intro f hf
        have pos := (mem_support _ _).mp hf
        change 0 < (push (push (draw _ ne) (byColor C)) (fun w => omitFace C w j)).mass f at pos
        rw [push_comp] at pos
        obtain ⟨a,eq,_⟩ := (push_mass_pos_iff ..).mp pos
        have color : f.1=j := (congrArg Sigma.fst eq).symm.trans (color_omitted C a j)
        obtain ⟨i,w⟩ := f
        dsimp at color
        subst i
        exact mem_image.mpr ⟨w,mem_univ _,rfl⟩
      have cap := (card_le_card sub).trans card_image_le
      rw [card_univ,Ordered.card (edges_uniform C j)] at cap
      have ll := log_le_log (Nat.cast_pos.mpr (card_pos.mpr (support_nonempty Q))) (Nat.cast_le.mpr cap)
      rw [Nat.cast_mul,log_mul (by positivity) (Nat.cast_ne_zero.mpr (card_pos.mpr (edge_nonempty C ne j)).ne')] at ll
      exact (support_bound Q).1.trans ll
    have om := (theorem2_5 P (@Ordered.tuple V (cliques C) (k+1))).trans (sum_le_sum (fun j _ => bound j))
    rw [full,Nat.add_one_sub_one,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at om
    have pp : 0<∏ i : Fin (k+1),((edges C i).card:ℝ) :=
      prod_pos fun i _ => Nat.cast_pos.mpr (card_pos.mpr (edge_nonempty C ne i))
    apply (log_le_log_iff (pow_pos (Nat.cast_pos.mpr (card_pos.mpr ne)) _)
      (mul_pos (pow_pos (by positivity) _) pp)).mp
    simpa only [log_mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) pp.ne',
      log_prod (fun i _ => Nat.cast_ne_zero.mpr (card_pos.mpr (edge_nonempty C ne i)).ne'),log_pow] using om
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero,zero_pow hk.ne']
    positivity

theorem κ_shearer {d : ℕ} (hd : 2≤d) : κ d ≤ ((d-1).factorial:ℝ)^d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
  apply csSup_le ⟨1,one_mem_ratios _⟩
  rintro r ⟨V,inst,dec,C,ne,rfl⟩
  apply (div_le_iff₀ (prod_pos (fun i _ => Nat.cast_pos.mpr (card_pos.mpr (ne i))))).mpr
  simpa only [Nat.add_one_sub_one] using color_order_count C (by omega)

end
end KKEntropy.Higher
