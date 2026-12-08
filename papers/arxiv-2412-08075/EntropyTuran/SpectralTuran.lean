import EntropyTuran.SpectralFamily

namespace EntropyTuran.Spectral
open CliquePowers CliquePowers.Entropy Finset Real SimpleGraph
open scoped Classical
noncomputable section

private def hostDensity {n : ℕ} (G : SimpleGraph (Fin n)) := radius (G.cliqueFinset 2) 2 1

/-- Blowup densities of the complete-graph-homomorphism-free graphs. -/
def graphValues (m : ℕ) : Set ℝ :=
  insert 0 {y | ∃n,∃G : SimpleGraph (Fin n), (¬Nonempty ((⊤ : SimpleGraph (Fin m)) →g G)) ∧
    hostDensity G=y}

private theorem complete_lower {r : ℕ} (hr : 0<r) (G : SimpleGraph (Fin r)) (allEdges : G=⊤) :
    1-1/(r:ℝ) ≤ hostDensity G := by
  let x (_ : Fin r) := (r:ℝ)⁻¹
  have rp := (Nat.cast_pos.mpr hr : 0<(r:ℝ))
  have hx : Normalized 1 x := ⟨fun _=>(inv_pos.mpr rp).le,by simp [x,rp.ne']⟩
  have value : polynomial (G.cliqueFinset 2) 2 x=1-1/(r:ℝ) := by
    rw [graph_polynomial]
    simp only [dotProduct,Matrix.mulVec,SimpleGraph.adjMatrix_apply,allEdges,SimpleGraph.top_adj,ite_mul,zero_mul,one_mul,x]
    have sum (j : Fin r) : (∑ l : Fin r,if j≠l then (r:ℝ)⁻¹ else 0) =
        (r:ℝ)*(r:ℝ)⁻¹-(r:ℝ)⁻¹ := by
      have part := eq_sub_of_add_eq (sum_erase_add (s:=univ) (fun _ : Fin r=>(r:ℝ)⁻¹) (mem_univ j))
      simpa only [sum_ite,Finset.filter_ne,sum_const_zero,add_zero,sum_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul] using part
    simp only [sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [rp.ne']
  have bdd : BddAbove (insert 0 {y | ∃ z : Fin r→ℝ, Normalized 1 z ∧ polynomial (G.cliqueFinset 2) 2 z=y}) := by
    refine ⟨Fintype.card (Edge (G.cliqueFinset 2) 2),?_⟩
    rintro _ (rfl|⟨w,hw,rfl⟩)
    · exact Nat.cast_nonneg _
    have total : ∑j,w j=1 := by simpa only [rpow_one] using hw.2
    have le (j : Fin r) : w j≤1 := (single_le_sum (fun v _=>hw.1 v) (mem_univ j)).trans_eq total
    calc
      _ ≤ ∑ _ : Edge (G.cliqueFinset 2) 2,(1:ℝ) := sum_le_sum (fun s _=>
        prod_le_one (fun _ _=>hw.1 _) (fun _ _=>le _))
      _ = _ := by simp
  exact (le_csSup bdd (Or.inr ⟨x,hx,value⟩))

/-- The global equivalence of the entropic and density Turán theorems.
The parameter on the right can be the Turán density by Theorem 1.5. -/
theorem corollary5_7_density {r : ℕ} (hr : 0<r) {δ : ℝ} (density : δ=sSup (graphValues (r+1))) :
    (∀(n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree (r+1) →
      ∀P : Law (Edge (G.cliqueFinset 2) 2),Symmetric P → exp (logScore 1 0 P)≤1-1/(r:ℝ)) ↔
      δ=1-1/(r:ℝ) := by
  have nn : 0≤1-1/(r:ℝ) := sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hr)).mpr (by exact_mod_cast hr))
  have upper : BddAbove (graphValues (r+1)) := ⟨1, by
    rintro _ (rfl|⟨n,G,_,rfl⟩)
    · exact zero_le_one
    · exact radius_one_le_one _ _⟩
  have nonempty : (graphValues (r+1)).Nonempty := ⟨0,Or.inl rfl⟩
  have live (n : ℕ) (G : SimpleGraph (Fin n)) (free : G.CliqueFree (r+1)) :
      hostDensity G≤δ := by
    rw [density]
    exact le_csSup upper (Or.inr ⟨n,G,(cliqueFree_iff_no_hom _ _).mp free,rfl⟩)
  constructor
  · intro entropy
    apply le_antisymm
    · rw [density]; apply csSup_le nonempty
      rintro _ (rfl|⟨n,G,free,rfl⟩)
      · exact nn
      · exact (corollary5_7 G hr).mp (entropy n G) free
    · have free : (⊤ : SimpleGraph (Fin r)).CliqueFree (r+1) := cliqueFree_of_card_lt (by simp)
      have low := complete_lower hr (⊤ : SimpleGraph (Fin r)) rfl
      exact low.trans (live r (⊤ : SimpleGraph (Fin r)) free)
  · intro eq n G free
    exact (scores_le_iff zero_lt_one (0 : Fin 2) nn).mpr ((live n G free).trans_eq eq)

end
end EntropyTuran.Spectral
