import EdgeInducibility.StarExpansion

namespace EdgeInducibility
open Filter Finset SimpleGraph
open scoped Classical Topology
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)

private theorem upper_counts (m : ℕ) : edgeExtremum (corona G) m≤vertexExtremum G m := by
  apply csSup_le'
  rintro c ⟨n,H,edges,rfl⟩
  have h := (corona_pinch G H).trans (copies_le_vertexExtremum G (Pinch.host H).forget)
  simpa only [H.card_edgeSet,edges] using h

private theorem vertex_cap (n : ℕ) : vertexExtremum G n≤n.choose (Fintype.card V) := by
  obtain ⟨H,eq⟩ := vertexExtremum_attained G n
  simpa only [←eq,Fintype.card_fin] using copies_le_choose G H

private theorem star_lower (H : SimpleGraph W) (hn : 0<Fintype.card W) :
    (copies G H:ℝ)/(Fintype.card W:ℝ)^(Fintype.card V)≤
      limsup (fun m:ℕ=>(edgeExtremum (corona G) m:ℝ)/(m:ℝ)^(Fintype.card V)) atTop := by
  let m (s : ℕ) := (blowup (corona H) (starWeight s)).edgeFinset.card
  apply powers_give_limsup (d:=1) (c:=H.edgeFinset.card) hn (by decide) m _
  · intro s _
    simp [m,StarExpansion.edge_count,mul_comm,add_comm]
  · intro s
    rw [pow_one]
    apply (star_copies G H s).trans
    apply copies_le_edgeExtremum
    intro x
    exact ⟨LocalGraph.mate x,Or.inl ((LocalGraph.mate_eq_iff _ _).mp rfl)⟩
  · exact LocalGraph.normalized_bound _ _ (fun n=>(upper_counts G n).trans (vertex_cap G n))

/-- The direct Section 3 proof. In an arbitrary host pinch its edges, and in
the reverse direction attach s leaves to each vertex of an extremal ordinary host. -/
theorem theorem3_2_direct :
    vertexInducibility G/((2:ℝ)^Fintype.card V*(Fintype.card V).factorial)=
      edgeInducibility (corona G)/(aut (corona G):ℝ) := by
  let k := Fintype.card V
  let E := fun n:ℕ=>(edgeExtremum (corona G) n:ℝ)/(n:ℝ)^k
  let U := fun n:ℕ=>(vertexExtremum G n:ℝ)/(n:ℝ)^k
  have coE := isCoboundedUnder_le_of_eventually_le atTop (x:=0) (Eventually.of_forall fun n:ℕ=>
    show 0≤E n by dsimp [E]; positivity)
  have coU := isCoboundedUnder_le_of_eventually_le atTop (x:=0) (Eventually.of_forall fun n:ℕ=>
    show 0≤U n by dsimp [U]; positivity)
  have up : limsup E atTop ≤ limsup U atTop :=
    limsup_le_limsup (Eventually.of_forall fun n=>div_le_div_of_nonneg_right
      (show (edgeExtremum (corona G) n:ℝ)≤(vertexExtremum G n:ℝ) by exact_mod_cast upper_counts G n)
      (show 0≤(n:ℝ)^k by positivity)) coE (LocalGraph.normalized_bound _ k (vertex_cap G))
  have low : limsup U atTop≤limsup E atTop := by
    apply limsup_le_of_le coU
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    obtain ⟨H,eq⟩ := vertexExtremum_attained G n
    simpa only [E,U,k,Fintype.card_fin,eq] using star_lower G H (by rw [Fintype.card_fin]; omega)
  have ev : edgeInducibility (corona G)=limsup E atTop*((aut (corona G):ℝ)/2^k) :=
    (LocalGraph.plain G).edge_power_normalization (LocalGraph.plain_simple G)
  have uv : limsup U atTop=vertexInducibility G/(k.factorial:ℝ) :=
    limsup_choose_normalization k _ (vertex_cap G)
  rw [ev,le_antisymm up low,uv]
  have au : (0:ℝ)<aut (corona G) := by exact_mod_cast aut_pos _
  change _/((2:ℝ)^k*k.factorial)=_
  field_simp

end
end EdgeInducibility
