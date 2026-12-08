import EdgeInducibility.SandwichUpper
import EdgeInducibility.MatchedCopies
import EdgeInducibility.BlowupCopies
import EdgeInducibility.PowerBlowup
import EdgeInducibility.PowerLimit
import EdgeInducibility.Extrema

namespace EdgeInducibility.LocalGraph
open Finset Filter SimpleGraph Real
open scoped Topology Classical
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] (L : LocalGraph V)

theorem fixed_host_lower (simple : L.SignedSimple) (H : LocalGraph W) (acyclic : H.Acyclic)
    (hn : 0<Fintype.card W) : (L.copies H:ℝ)/(Fintype.card W:ℝ)^(Fintype.card V) ≤
      limsup (fun m:ℕ=>(edgeExtremum L.matched m:ℝ)/(m:ℝ)^(Fintype.card V)) atTop := by
  obtain ⟨O⟩ := H.proposition4_8 acyclic
  let m (t : ℕ) := (blowup H.matched (O.weights t)).edgeFinset.card
  apply powers_give_limsup hn O.degree_pos m _ O.edges_between _
    (normalized_bound _ _ (fun l=>(Pinch.extremum_le L simple l).trans (L.extremum_le_choose l false)))
  intro t
  refine (weighted_pairSets L H (O.weights t) (t^O.degree) (O.paired_weights t)).trans ?_
  refine (blowup_copies L.matched H.matched (O.weights t)).trans ?_
  apply copies_le_edgeExtremum
  intro x
  exact ⟨mate x,Or.inl ((mate_eq_iff _ _).mp rfl)⟩

theorem theorem4_12_lower (simple : L.SignedSimple) :
    L.inducibility true ≤ (2:ℝ)^Fintype.card V*(Fintype.card V).factorial/(aut L.matched:ℝ)*
      edgeInducibility L.matched := by
  let k := Fintype.card V
  let D := limsup (fun m:ℕ=>(edgeExtremum L.matched m:ℝ)/(m:ℝ)^k) atTop
  have finite : ∀ᶠ n:ℕ in atTop,(L.extremum n true:ℝ)/(n:ℝ)^k≤D := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    obtain ⟨H,acyc,eq⟩ := L.extremum_attained n true
    simpa only [Fintype.card_fin,eq] using L.fixed_host_lower simple H (acyc rfl) (by rw [Fintype.card_fin]; omega)
  have bound := limsup_le_of_le
    (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall (fun n:ℕ=>
      show 0≤(L.extremum n true:ℝ)/(n:ℝ)^k by positivity))) finite
  rw [limsup_choose_normalization k _ (fun n=>L.extremum_le_choose n true)] at bound
  have facPos : 0<(k.factorial:ℝ) := by positivity
  have autPos : 0<(aut L.matched:ℝ) := by exact_mod_cast aut_pos L.matched
  have bnd := (div_le_iff₀ facPos).mp bound
  rw [L.edge_power_normalization simple]
  change _≤(2:ℝ)^k*k.factorial/(aut L.matched:ℝ)*(D*((aut L.matched:ℝ)/2^k))
  convert bnd using 1 <;> first | rfl | field_simp

/-- Theorem 4.12 for a graph in the coordinates supplied by its perfect matching. -/
theorem theorem4_12 (simple : L.SignedSimple) (_unique : L.VerticalUnique) :
    L.inducibility true ≤ (2:ℝ)^Fintype.card V*(Fintype.card V).factorial/(aut L.matched:ℝ)*
      edgeInducibility L.matched ∧
    (2:ℝ)^Fintype.card V*(Fintype.card V).factorial/(aut L.matched:ℝ)*edgeInducibility L.matched ≤
      L.inducibility false := ⟨L.theorem4_12_lower simple,L.theorem4_12_upper simple⟩

end
end EdgeInducibility.LocalGraph
