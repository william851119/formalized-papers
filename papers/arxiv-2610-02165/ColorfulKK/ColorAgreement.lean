import ColorfulKK.CellMarkov

namespace ColorfulKK.Stability
open CliquePowers.Entropy EntropyTuran.Mixture EntropyTuran.Tents Finset Real
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X]

def indicator (E : X→Prop) (x : X) : ℝ := if E x then 1 else 0
theorem mean_indicator (P : Law X) (E : X→Prop) : mean P (indicator E)=eventMass P (univ.filter E) := by
  classical
  simp [mean,indicator,eventMass,mul_ite,Finset.sum_filter]

theorem indicator_le_tv (P Q : Law X) (E : X→Prop) : mean Q (indicator E)≤mean P (indicator E)+tv P Q := by
  have h := (abs_le.mp ((tv_event_max P Q).1 (univ.filter E))).1
  rw [mean_indicator,mean_indicator]; linarith

theorem mean_zero_of (P : Law X) (E : X→Prop) (safe : ∀x,0<P.mass x→¬E x) : mean P (indicator E)=0 := by
  apply sum_eq_zero; intro x _
  rcases (P.nonneg x).eq_or_lt with z|pos
  · simp [←z]
  · simp [indicator,safe x pos]

def Agree {r : ℕ} (a b : Option (Fin r)) : Prop := ∃c,a=some c ∧ b=some c
theorem agree_trans {r : ℕ} {a b c : Option (Fin r)} (ab : Agree a b) (bc : Agree b c) : Agree a c := by
  obtain ⟨u,au,bu⟩ := ab
  obtain ⟨v,bv,cv⟩ := bc
  exact ⟨u,au,cv.trans (bv.symm.trans bu)⟩

end
end ColorfulKK.Stability

namespace ColorfulKK.Triangle
open CliquePowers CliquePowers.Entropy EntropyTuran.Mixture EntropyTuran.Tents Finset Real Stability
open scoped Classical
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I] {r : ℕ} (G : Graph V r) (P : Law (Ω G))
def doubleView (z : Ω G×V) := ((G.vertex 0 z.1,z.2),G.vertex 1 z.1)
def failedOne (z : (V×V)×V) := ¬Agree (G.color z.1.1 z.2) (G.color z.1.2 z.2)
def edgeRow := rowLaw P (G.vertex 0) (G.vertex 1)

theorem edgePair_law : push P (G.pair 0 1)=joint (push P (G.vertex 0)) (edgeRow G P) :=
  (resample_pair P (G.vertex 0) (G.vertex 1)).symm.trans (joint_observe P (G.vertex 0) (edgeRow G P))

theorem double_agree : mean (push (extension G P 0) (doubleView G)) (indicator (failedOne G))=0 := by
  apply mean_zero_of; intro z pos
  obtain ⟨⟨a,v⟩,rfl,pv⟩ := (push_mass_pos_iff ..).mp pos
  obtain ⟨b,obs,rfl⟩ := extension_candidate G P 0 a v pv
  obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (G.colored a (by decide : (0:Fin 3)≠1))
  have edge : G.edgeColor 0 1 a=G.edgeColor 0 1 b := congrArg (fun t : Refined V r=>t.2.1) obs
  have second : G.vertex 1 a=G.vertex 1 b := congrArg (fun t : Refined V r=>t.1.1) obs
  intro bad
  apply bad
  refine ⟨c,hc,?_⟩
  change G.color (G.vertex 0 b) (G.vertex 1 a)=_
  rw [second]; exact edge.symm.trans hc

theorem first_clone (sym : G.Symmetric P) (s : Scale r (slack G P))
    (A : I→Law V) (disj : ∀i j,i≠j→Disjoint (support (A i)) (support (A j)))
    (same : tv (sourcePair G P) (modelDiagonal A)≤18*(r:ℝ)^2*sqrt (slack G P))
    (dist : tv (push P (G.pair 0 1)) (modelPair A)≤168*(r:ℝ)^2*sqrt (slack G P)) :
    mean (sharedTriple A) (indicator (failedOne G))≤208*(r:ℝ)^2*sqrt (slack G P) := by
  let X := push P (G.vertex 0)
  let R := extension G P 0
  let T := push R (doubleView G)
  let C := fork X (firstRow G P) (edgeRow G P)
  have res := lemma6_23 G P s.colors sym
  have view : push (refresh R (G.vertex 0)) (doubleView G)=C := by
    have eq : refresh R (G.vertex 0)=joint P (firstRow G P ∘ G.vertex 0) := by unfold refresh; rw [extension_old]; rfl
    rw [eq]; exact fork_marginalized P (G.vertex 0) (G.vertex 1) (firstRow G P)
  have left := (tv_push R (refresh R (G.vertex 0)) (doubleView G))
  rw [view] at left
  have cen := (lemma6_25_single G P A).trans same
  have right := proposition6_16 X (modelSingle A) (firstRow G P) (sameKernel A) (edgeRow G P) (otherKernel A)
  rw [←shared_kernel A disj,←diagonal_kernel A disj,←pair_kernel A disj,←sourcePair_law,←edgePair_law] at right
  have mag : 2*sqrt (slack G P/2)/(fullWeights G P).mass 0≤4*(r:ℝ)^2*sqrt (slack G P) := by
    have w := (first_weight_bounds G P sym s).1
    have cast := s.cast
    have two : 0<2*(r:ℝ)^2 := by positivity
    have wpos := (one_div_pos.mpr two).trans_le w
    apply (div_le_iff₀ wpos).mpr
    nlinarith [s.root_half,mul_le_mul_of_nonneg_right ((div_le_iff₀ two).mp w) (sqrt_nonneg (slack G P))]
  have l : tv T C≤4*(r:ℝ)^2*sqrt (slack G P) := left.trans (res.trans mag)
  have t := tv_triangle T C (sharedTriple A)
  have cap := indicator_le_tv T (sharedTriple A) (failedOne G)
  have zero : mean T (indicator (failedOne G))=0 := double_agree G P
  change tv C (sharedTriple A)≤_ at right
  change tv X _≤_ at cen
  linarith

end
end ColorfulKK.Triangle
