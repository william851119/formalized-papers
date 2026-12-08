import EntropyTuran.SpectralGraph
import EntropyTuran.SpectralMatrix
import EntropyTuran.SpectralMultiplier

namespace EntropyTuran.Spectral
open CliquePowers CliquePowers.Entropy Finset Matrix Real
open scoped Classical ENNReal InnerProductSpace
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Example 5.3. The graph 2-spectral radius is the usual spectral radius
of its real symmetric adjacency matrix. -/
theorem graph_radius : ENNReal.ofReal (radius (G.cliqueFinset 2) 2 2) =
    spectralRadius ℝ (G.adjMatrix ℝ) := by
  let M := G.adjMatrix ℝ
  have h : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (G.isAdjMatrix_adjMatrix ℝ).symm
  cases isEmpty_or_nonempty V with
  | inl empty =>
    have r : IsGreatest (insert 0 {y | ∃ x : V→ℝ, Normalized 2 x ∧ polynomial (G.cliqueFinset 2) 2 x=y}) 0 := by
      refine ⟨Or.inl rfl,?_⟩
      rintro _ (rfl|⟨x,hx,rfl⟩)
      · exact le_rfl
      · have norm := hx.2; simp at norm
    rw [radius,r.csSup_eq,spectralRadius,h.spectrum_real_eq_range_eigenvalues]
    simp
  | inr occupied =>
    obtain ⟨t,_,dominates⟩ := univ.exists_max_image (fun j=>|h.eigenvalues j|) univ_nonempty
    have cap (j) := dominates j (mem_univ j)
    let R := |h.eigenvalues t|
    have upper (x : V→ℝ) (hx : Normalized 2 x) : polynomial (G.cliqueFinset 2) 2 x≤R := by
      have sq : ∑j,x j^2=1 := by simpa only [rpow_two] using hx.2
      rw [graph_polynomial]
      simpa only [sq,mul_one] using rayleigh_bound h x cap
    let u := h.eigenvectorBasis t
    let x (i : V) := |u i|
    have unit : Normalized 2 x := by
      refine ⟨fun i=>abs_nonneg _,?_⟩
      simp only [x,rpow_two,sq_abs,←EuclideanSpace.real_norm_sq_eq,u,h.eigenvectorBasis.orthonormal.1 t,one_pow]
    have eval : h.eigenvalues t = polynomial (G.cliqueFinset 2) 2 (fun v=>u v) := by
      rw [graph_polynomial,h.eigenvalues_eq t]
      rfl
    have attains : polynomial (G.cliqueFinset 2) 2 x=R := by
      apply le_antisymm (upper x unit)
      change |h.eigenvalues t|≤_
      rw [eval]
      exact polynomial_abs G _
    have best : IsGreatest (insert 0 {y | ∃ z : V→ℝ, Normalized 2 z ∧ polynomial (G.cliqueFinset 2) 2 z=y}) R := by
      refine ⟨Or.inr ⟨x,unit,attains⟩,?_⟩
      rintro _ (rfl|⟨z,hz,rfl⟩)
      · exact abs_nonneg _
      · exact upper z hz
    rw [radius,best.csSup_eq,spectralRadius_at h t cap]

/-- In the two-coordinate case the entropic objective is the conditional entropy
of the second endpoint given the first, in nats. -/
theorem graph_score (P : Law (Edge (G.cliqueFinset 2) 2)) :
    logScore 2 0 P = given P (fun s=>Ordered.tuple s 1) (fun s=>Ordered.tuple s 0) := by
  have inj : Function.Injective (fun s : Edge (G.cliqueFinset 2) 2=>(Ordered.tuple s 0,Ordered.tuple s 1)) := by
    intro a b eq
    apply (graphPairs G).injective
    exact Subtype.ext eq
  simp only [logScore,given,nats_push_inj _ _ inj,marginal]
  norm_num

/-- Example 5.3 in the form that supplies the edge law for Theorems 1.3 and 7.1. -/
theorem exists_graph_law [Nonempty (Edge (G.cliqueFinset 2) 2)] :
    ∃ P : Law (Edge (G.cliqueFinset 2) 2), Symmetric P ∧
      log (spectralRadius ℝ (G.adjMatrix ℝ)).toReal / log 2 =
        given P (fun s=>Ordered.tuple s 1) (fun s=>Ordered.tuple s 0) / log 2 := by
  obtain ⟨P,opt,best⟩ := exists_maximizer (A:=G.cliqueFinset 2) (by norm_num : (0:ℝ)<2) (0 : Fin 2)
  rw [proposition5_4 _ (by norm_num)] at best
  refine ⟨P,opt.1,?_⟩
  rw [←graph_radius,←best,ENNReal.toReal_ofReal (exp_pos _).le,log_exp,graph_score]

/-- A symmetric law on pairs of graph vertices in the form used in the
graph applications of Proposition 5.4. -/
theorem exists_graph_endpoints [Nonempty (Edge (G.cliqueFinset 2) 2)] :
    ∃ μ : Law (V×V), push μ Prod.swap=μ ∧
      (∀z,0<μ.mass z → G.Adj z.1 z.2) ∧
      log (spectralRadius ℝ (G.adjMatrix ℝ)).toReal / log 2 = given μ Prod.snd Prod.fst/log 2 := by
  obtain ⟨P,symm,eq⟩ := exists_graph_law G
  let f (s : Edge (G.cliqueFinset 2) 2) := (Ordered.tuple s 0,Ordered.tuple s 1)
  let e : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have sw : Prod.swap ∘ f = f ∘ Ordered.reindex e := by
    funext s
    simp only [Function.comp_apply,f,Prod.swap_prod_mk,Ordered.reindex_tuple,e,Equiv.swap_apply_left,Equiv.swap_apply_right]
  refine ⟨push P f,?_,?_,?_⟩
  · rw [push_comp,sw,←push_comp,symm e]
  · intro z live
    obtain ⟨s,rfl,_⟩ := (push_mass_pos_iff P f z).mp live
    exact (graphPairs G s).prop
  · rw [eq]; simp only [given,push_comp,Function.comp_def,f]

end
end EntropyTuran.Spectral
