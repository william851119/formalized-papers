import ColorfulKK.TriangleCount
import ColorfulKK.Independence

namespace ColorfulKK.Triangle
open CliquePowers CliquePowers.Entropy Real Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)

/-- Equality in the numerical bound, with the positive-edge hypothesis of Theorem 1.4. -/
structure Extremal : Prop where
  positive : 0<(G.cliques 2).card
  count : ((G.cliques 3).card:ℝ)=sqrt (2*((r:ℝ)-2)/(9*r))*((G.cliques 2).card:ℝ)^(3/2:ℝ)

omit [DecidableEq V] in
theorem extremal_sample (hr : 3≤r) (H : Extremal G) : Nonempty (Ω G) := by
  have cr : (3:ℝ)≤r := by exact_mod_cast hr
  have edge : (0:ℝ)<(G.cliques 2).card := Nat.cast_pos.mpr H.positive
  have tri : (0:ℝ)<(G.cliques 3).card := H.count ▸ mul_pos (sqrt_pos.mpr (div_pos (by linarith) (by positivity)))
    (rpow_pos_of_pos edge _)
  exact Ordered.inhabited (card_pos.mp (Nat.cast_pos.mp tri)) (G.cliques_uniform 3)

theorem edge_state (hr : 3≤r) (H : Extremal G) (ne : Nonempty (Ω G)) :
    let P := Ordered.law ne
    let Q := push P (G.pair 0 1)
    slack G P=0 ∧ support Q=G.directed ∧ ∀a∈G.directed,Q.mass a=1/(2*(G.cliques 2).card:ℝ) := by
  dsimp only
  let P := Ordered.law ne
  let Q := push P (G.pair 0 1)
  let m : ℝ := (G.cliques 2).card
  let T : ℝ := (G.cliques 3).card
  have cr : (3:ℝ)≤r := by exact_mod_cast hr
  have mp : 0<m := Nat.cast_pos.mpr H.positive
  have tp : 0<T := Nat.cast_pos.mpr (card_pos.mpr ⟨ne.some.1.val,ne.some.1.prop⟩)
  have sq : 9*(r:ℝ)*T^2=2*((r:ℝ)-2)*m^3 := by
    have ce := congrArg (fun x : ℝ=>x^2) H.count
    have po : (m^(3/2:ℝ))^2=m^3 := by rw [←rpow_natCast,←rpow_mul mp.le]; norm_num
    change T^2=(sqrt (2*((r:ℝ)-2)/(9*r))*m^(3/2:ℝ))^2 at ce
    rw [mul_pow,sq_sqrt (div_nonneg (by linarith) (by positivity)),po,div_mul_eq_mul_div,
      eq_div_iff (by positivity : (9*(r:ℝ))≠0)] at ce
    linarith only [ce]
  have ent : nats P=log (6*T) := by
    simpa only [show Nat.factorial 3=6 by decide,Nat.cast_ofNat,P,T] using G.uniform_entropy ne
  have id : 2*nats P=3*log (2*m)+log (((r:ℝ)-2)/r) := by
    apply exp_injective
    rw [ent,two_mul,exp_add,exp_log (by positivity),exp_add,
      show 3*log (2*m)=log (2*m)+log (2*m)+log (2*m) by ring,
      exp_add,exp_add,exp_log (by positivity),exp_log (div_pos (by linarith) (by linarith))]
    rw [←mul_div_assoc,eq_div_iff (by linarith : (r:ℝ)≠0)]
    linarith only [sq]
  have main := theorem1_3_nats G hr P (G.uniform_symmetric ne)
  have limit := G.pair_entropy_bound P 0 1 (by decide)
  change nats Q≤log (2*m) at limit
  change 2*nats P≤3*nats Q+_ at main
  have exactQ : nats Q=log (2*m) := by linarith
  have sub : support Q⊆G.directed := by
    intro z hz
    obtain ⟨a,rfl,_⟩ := (push_mass_pos_iff ..).mp ((mem_support Q _).mp hz)
    exact G.pair_mem_directed _ _ (by decide) a
  have hi := (card_le_card sub).trans G.card_directed
  have lim := (support_bound Q).1
  have nz : (0:ℝ)<(support Q).card := Nat.cast_pos.mpr (card_pos.mpr (support_nonempty Q))
  have lower : 2*m≤(support Q).card := (log_le_log_iff (by positivity) nz).mp (exactQ ▸ lim)
  have eqN : (support Q).card=2*(G.cliques 2).card := le_antisymm hi (by dsimp only [m] at lower; exact_mod_cast lower)
  have eqD : support Q=G.directed := eq_of_subset_of_card_le sub (by rw [eqN]; exact G.card_directed)
  have num : ((support Q).card:ℝ)=2*m := by dsimp only [m]; exact_mod_cast eqN
  have val := (support_bound Q).2.mp (num ▸ exactQ)
  change slack G P=0 ∧ support Q=G.directed ∧ _
  refine ⟨?_,eqD,?_⟩
  · change 3*nats Q+_-2*nats P=0; linarith
  · intro z hz; rw [←eqD] at hz; simpa only [num,one_div] using val z hz

end
end ColorfulKK.Triangle
