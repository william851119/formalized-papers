import EntropyTuran.EntropicTuran
import EntropyTuran.SpectralAdjacency
import EntropyTuran.TreeSampling
import EntropyTuran.TreePath

namespace EntropyTuran
open CliquePowers CliquePowers.Entropy Finset SimpleGraph Real
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj]

theorem Spectral.radius_edgeless (A : Finset (Finset V)) (k : ℕ) (p : ℝ)
    [IsEmpty (Spectral.Edge A k)] : Spectral.radius A k p=0 := by
  apply IsGreatest.csSup_eq
  refine ⟨Or.inl rfl,?_⟩
  rintro y (rfl|⟨x,_,rfl⟩)
  · exact le_rfl
  · simp [Spectral.polynomial]

/-- Theorem 1.3. Apply the entropic Turán inequality to the optimizing
stationary edge law and sample a homomorphism from the tree. -/
theorem theorem1_3 {r : ℕ} (hr : 2≤r) (free : G.CliqueFree (r+1))
    (T : SimpleGraph W) (ht : T.IsTree) :
    (spectralRadius ℝ (G.adjMatrix ℝ)).toReal ^ Fintype.card W ≤
      (1-1/(r:ℝ))*(Nat.card (T →g G):ℝ) := by
  haveI : Nonempty W := ht.connected.nonempty
  have posW := Fintype.card_pos (α:=W)
  have factor : 0≤1-1/(r:ℝ) := by
    have h : (1:ℝ)≤r := by exact_mod_cast (show 1≤r by omega)
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr h)
  cases isEmpty_or_nonempty (Spectral.Edge (G.cliqueFinset 2) 2) with
  | inl empty =>
    rw [←Spectral.graph_radius,Spectral.radius_edgeless,ENNReal.ofReal_zero,
      ENNReal.toReal_zero,zero_pow posW.ne']
    exact mul_nonneg factor (Nat.cast_nonneg _)
  | inr occupied =>
    obtain ⟨μ,symm,edges,logEq⟩ := Spectral.exists_graph_endpoints G
    obtain ⟨x,_,z,maximum,_⟩ := Spectral.common_max (G.cliqueFinset 2) (by norm_num : (0:ℝ)<2) (0 : Fin 2)
    have positive : 0<(spectralRadius ℝ (G.adjMatrix ℝ)).toReal := by
      rw [←Spectral.graph_radius,maximum,ENNReal.toReal_ofReal z.le]
      exact z
    have eq : log (spectralRadius ℝ (G.adjMatrix ℝ)).toReal=given μ Prod.snd Prod.fst :=
      (div_left_inj' (log_pos (by norm_num : (1:ℝ)<2)).ne').mp logEq
    have opt : exp (given μ Prod.snd Prod.fst)=(spectralRadius ℝ (G.adjMatrix ℝ)).toReal := by
      rw [←eq,exp_log positive]
    obtain ⟨posHom,ent⟩ := Tree.tree_hom_entropy G μ symm edges T ht
    have cap := theorem1_2 G (by omega : 0<r) free μ symm edges
    calc
      _ = exp (given μ Prod.snd Prod.fst-nats (push μ Prod.fst)) *
          exp (nats (push μ Prod.fst)+(Fintype.card W-1:ℕ)*given μ Prod.snd Prod.fst) := by
            rw [←opt,←exp_nat_mul,←exp_add,Nat.cast_sub (by omega : 1≤Fintype.card W),Nat.cast_one]
            congr 1
            ring
      _ ≤ _ := mul_le_mul cap ((exp_le_exp.mpr ent).trans_eq (exp_log (Nat.cast_pos.mpr posHom)))
        (exp_pos _).le factor

/-- Theorem 1.4, the specialization to paths of every positive order. -/
theorem theorem1_4_walks {r ℓ : ℕ} (hr : 2≤r) (free : G.CliqueFree (r+1)) (positive : 0<ℓ) :
    (spectralRadius ℝ (G.adjMatrix ℝ)).toReal ^ ℓ ≤
      (1-1/(r:ℝ))*(Nat.card (Tree.WalkOfOrder G ℓ):ℝ) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  simpa only [Fintype.card_fin,Nat.card_congr (Tree.walkHom G (n+1))] using
    theorem1_3 G hr free _ (Tree.path_tree n)

/-- Theorem 1.4. Orders one and two count vertices and oriented edges. -/
theorem theorem1_4 {r : ℕ} (hr : 2≤r) (free : G.CliqueFree (r+1)) :
    (spectralRadius ℝ (G.adjMatrix ℝ)).toReal ≤ (1-1/(r:ℝ))*Fintype.card V ∧
    (spectralRadius ℝ (G.adjMatrix ℝ)).toReal^2 ≤ (1-1/(r:ℝ))*(2*G.edgeFinset.card) ∧
    ∀ℓ : ℕ,0<ℓ → (spectralRadius ℝ (G.adjMatrix ℝ)).toReal ^ ℓ ≤
      (1-1/(r:ℝ))*(Nat.card (Tree.WalkOfOrder G ℓ):ℝ) := by
  refine ⟨?_,?_,fun _ h=>theorem1_4_walks G hr free h⟩
  · simpa only [pow_one,Tree.walks_one,Nat.card_eq_fintype_card] using
      theorem1_4_walks G hr free (by decide : 0<1)
  · simpa only [Tree.walks_two,Nat.cast_mul,Nat.cast_ofNat] using
      theorem1_4_walks G hr free (by decide : 0<2)

end
end EntropyTuran
