import EntropyTuran.TreeTuran

namespace EntropyTuran.Spectral
open CliquePowers CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem entropy_le_card {Ω : Type*} [Fintype Ω] (P : Law Ω) :
    nats P≤log (Fintype.card Ω) :=
  (support_bound P).1.trans (log_le_log (Nat.cast_pos.mpr (card_pos.mpr (support_nonempty P)))
    (Nat.cast_le.mpr (card_le_univ _)))

private theorem graph_ordered_card :
    Fintype.card (Edge (G.cliqueFinset 2) 2)=2*G.edgeFinset.card := by
  let e : {z : V×V // G.Adj z.1 z.2} ≃ G.Dart :=
    ⟨fun z=>⟨z.val,z.prop⟩,fun z=>⟨z.toProd,z.adj⟩,fun _=>rfl,fun _=>rfl⟩
  exact (Fintype.card_congr ((graphPairs G).trans e)).trans G.dart_card_eq_twice_card_edges

private theorem graph_joint_bound {r : ℕ} (hr : 0<r) (free : G.CliqueFree (r+1))
    (P : Law (Edge (G.cliqueFinset 2) 2)) (symm : Symmetric P) :
    nats P-2*nats (marginal 0 P)≤log (1-1/(r:ℝ)) := by
  let f (s : Edge (G.cliqueFinset 2) 2) := (Ordered.tuple s 0,Ordered.tuple s 1)
  let μ := push P f
  let e : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have sw : Prod.swap ∘ f = f ∘ Ordered.reindex e := by
    funext s
    simp only [Function.comp_apply,f,Prod.swap_prod_mk,Ordered.reindex_tuple,e,Equiv.swap_apply_left,Equiv.swap_apply_right]
  have eq : push μ Prod.swap=μ := by
    change push (push P f) _=_
    rw [push_comp,sw,←push_comp,symm e]
  have edges (z) (live : 0<μ.mass z) : G.Adj z.1 z.2 := by
    obtain ⟨s,rfl,_⟩ := (push_mass_pos_iff P f z).mp live
    exact (graphPairs G s).prop
  have cap := log_le_log (exp_pos _) (theorem1_2 G hr free μ eq edges)
  have inj : Function.Injective f := fun _ _ he=>(graphPairs G).injective (Subtype.ext he)
  have marg : push μ Prod.fst=marginal 0 P := by
    change push (push P f) _=_
    rw [push_comp]; rfl
  have inner : nats (push μ (fun a : V×V=>(a.1,a.2)))=nats P := by
    rw [nats_push_inj _ _ (show Function.Injective (fun a : V×V=>(a.1,a.2)) from fun _ _ h=>h)]
    exact nats_push_inj _ _ inj
  rw [log_exp,given,marg,inner] at cap
  linarith

/-- Theorem 5.8 (Kang–Nikiforov). The two entropy decompositions bound the
p-spectral radius by the orders of the vertex set and of the oriented edge set. -/
theorem theorem5_8 {r : ℕ} (hr : 2≤r) (free : G.CliqueFree (r+1)) {p : ℝ} (hp : 1≤p) :
    radius (G.cliqueFinset 2) 2 p ≤ (1-1/(r:ℝ))*(Fintype.card V:ℝ)^(2-2/p) ∧
    radius (G.cliqueFinset 2) 2 p ≤ (1-1/(r:ℝ))^(1/p)*(2*(G.edgeFinset.card:ℝ))^(1-1/p) := by
  let c : ℝ := 1-1/(r:ℝ)
  have cp : 0<c := by
    have h : (1:ℝ)<r := by exact_mod_cast (show 1<r by omega)
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr h)
  have pp : 0<p := by linarith
  have b : 0≤1-1/p := sub_nonneg.mpr ((div_le_one pp).mpr hp)
  have a : 0≤2-2/p := by linarith [show (2:ℝ)/p=2*(1/p) by ring]
  cases isEmpty_or_nonempty (Edge (G.cliqueFinset 2) 2) with
  | inl empty =>
    rw [radius_edgeless]
    exact ⟨mul_nonneg cp.le (rpow_nonneg (Nat.cast_nonneg _) _),
      mul_nonneg (rpow_nonneg cp.le _) (rpow_nonneg (by positivity) _)⟩
  | inr occupied =>
    obtain ⟨P,optimal,best⟩ := exists_maximizer (A:=G.cliqueFinset 2) pp (0 : Fin 2)
    rw [proposition5_4 _ pp] at best
    let E := nats P
    let H := nats (marginal 0 P)
    have gap : E-2*H≤log c := graph_joint_bound G (by omega) free P optimal.1
    have capH : H≤log (Fintype.card V) := entropy_le_card _
    have capE : E≤log (2*(G.edgeFinset.card:ℝ)) := by
      simpa only [graph_ordered_card,Nat.cast_mul,Nat.cast_ofNat] using entropy_le_card P
    haveI : Nonempty V := ⟨Ordered.tuple (Classical.arbitrary (Edge (G.cliqueFinset 2) 2)) 0⟩
    have nv : 0<(Fintype.card V:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have ne : 0<2*(G.edgeFinset.card:ℝ) := by
      have pos := Fintype.card_pos (α:=Edge (G.cliqueFinset 2) 2)
      rw [graph_ordered_card G] at pos
      exact_mod_cast pos
    change exp (E-(2:ℝ)/p*H)=_ at best
    rw [←best,rpow_def_of_pos nv,rpow_def_of_pos cp,rpow_def_of_pos ne,←exp_add]
    constructor
    · change exp _ ≤ c * exp _
      rw [←exp_log cp,←exp_add]
      apply exp_le_exp.mpr
      calc _ = (E-2*H)+H*(2-2/p) := by ring
           _ ≤ _ := add_le_add gap (mul_le_mul_of_nonneg_right capH a)
    · apply exp_le_exp.mpr
      have he := mul_le_mul_of_nonneg_right capE b
      have hg := mul_le_mul_of_nonneg_right gap (show 0≤1/p by positivity)
      calc _ = (E-2*H)*(1/p)+E*(1-1/p) := by ring
           _ ≤ _ := add_le_add hg he

end
end EntropyTuran.Spectral
