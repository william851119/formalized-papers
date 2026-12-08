import EntropyTuran.SpectralRadius
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Analysis.Matrix.Spectrum

namespace EntropyTuran.Spectral
open CliquePowers Finset Matrix Real Function
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- An order on a graph edge is an ordered adjacent pair. -/
def graphPairs : Edge (G.cliqueFinset 2) 2 ≃ {z : V×V // G.Adj z.1 z.2} := by
  let f (s : Edge (G.cliqueFinset 2) 2) : {z : V×V // G.Adj z.1 z.2} :=
    ⟨(Ordered.tuple s 0, Ordered.tuple s 1), (SimpleGraph.mem_cliqueFinset_iff.mp s.1.prop).isClique
      (s.2 0).prop (s.2 1).prop (fun eq => (by decide : (0:Fin 2)≠1) (Ordered.tuple_injective s eq))⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b eq
    apply Ordered.tuple_distinguishes
    funext i
    fin_cases i
    · exact congrArg (fun z=>z.val.1) eq
    · exact congrArg (fun z=>z.val.2) eq
  · rintro ⟨⟨a,b⟩,adj⟩
    let S : Finset V := {a,b}
    have size : S.card=2 := card_pair adj.ne
    have mem : S∈G.cliqueFinset 2 := SimpleGraph.mem_cliqueFinset_iff.mpr ⟨by
      simpa only [S,coe_insert,coe_singleton,SimpleGraph.isClique_pair] using (fun _ : a≠b => adj),size⟩
    let u : Fin 2 → ↥S := ![⟨a,by simp [S]⟩,⟨b,by simp [S]⟩]
    have bij : Bijective u := by
      constructor
      · intro i j eq; fin_cases i <;> fin_cases j <;> simp_all [u,Subtype.ext_iff,adj.ne,adj.ne.symm]
      · rintro ⟨v,hv⟩
        rcases (show v=a ∨ v=b by simpa [S] using hv) with rfl|rfl
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
    exact ⟨⟨⟨S,mem⟩,Equiv.ofBijective u bij⟩,rfl⟩

theorem graph_polynomial (x : V→ℝ) :
    polynomial (G.cliqueFinset 2) 2 x = x ⬝ᵥ ((G.adjMatrix ℝ) *ᵥ x) := by
  let g (z : V×V) := x z.1*x z.2
  calc
    _ = ∑ z : {z : V×V // G.Adj z.1 z.2}, g z.val := by
      apply (Fintype.sum_equiv (graphPairs G) ..)
      intro s
      simp only [monomial,Fin.prod_univ_two]
      rfl
    _ = ∑ z : V×V,if G.Adj z.1 z.2 then g z else 0 := by
      have sep := Fintype.sum_subtype_add_sum_subtype (fun z : V×V=>G.Adj z.1 z.2)
        (fun z => if G.Adj z.1 z.2 then g z else 0)
      have a (z : {z : V×V // G.Adj z.1 z.2}) : (if G.Adj z.val.1 z.val.2 then g z.val else 0)=g z.val := if_pos z.prop
      have b (z : {z : V×V // ¬G.Adj z.1 z.2}) : (if G.Adj z.val.1 z.val.2 then g z.val else 0)=0 := if_neg z.prop
      simpa only [a,b,sum_const_zero,add_zero] using sep
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [dotProduct,mulVec,SimpleGraph.adjMatrix_apply,ite_mul,one_mul,zero_mul,mul_sum,mul_ite,mul_zero,g]

theorem polynomial_abs (x : V→ℝ) :
    |polynomial (G.cliqueFinset 2) 2 x| ≤ polynomial (G.cliqueFinset 2) 2 (fun v=>|x v|) := by
  exact (abs_sum_le_sum_abs ..).trans_eq (sum_congr rfl (fun s _ => by
    change |∏j,x (Ordered.tuple s j)|=_
    rw [Finset.abs_prod]; rfl))

end
end EntropyTuran.Spectral
