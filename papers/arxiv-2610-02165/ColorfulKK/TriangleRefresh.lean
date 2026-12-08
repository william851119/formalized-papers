import ColorfulKK.Independence
import ColorfulKK.Refresh

namespace ColorfulKK.Triangle
open CliquePowers CliquePowers.Entropy EntropyTuran.Tents EntropyTuran.Mixture Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r) (P : Law (Ω G))

theorem full_old : push (fullMix G P) Prod.fst=P := common_marginal _ _ _ _ (extension_old G P)
theorem tail_old : push (tailMix G P) Prod.fst=P := common_marginal _ _ _ _ (fun i=>extension_old G P i.succ)

theorem lemma6_20 (hr : 3≤r) (sym : G.Symmetric P) :
    tv (fullMix G P) (refresh (fullMix G P) (G.vertex 0))≤sqrt (slack G P/2) ∧
    tv (fullMix G P) (freshIndependent G P)≤sqrt (slack G P/2) ∧
    tv (refresh (fullMix G P) (G.vertex 0)) (freshIndependent G P)≤2*sqrt (slack G P/2) := by
  let R := fullMix G P
  let f : Ω G×V→V×V := view (G.vertex 0)
  have sub := KKEntropy.joint_subadditive (push R f)
  rw [push_comp,push_comp] at sub
  have givenBound : given R Prod.snd (G.vertex 0 ∘ Prod.fst) ≤ nats (push R Prod.snd) := by
    change nats (push R f)-nats (push R (Prod.fst ∘ f))≤nats (push R (Prod.snd ∘ f))
    linarith
  have marg : push R Prod.snd=push P (G.vertex 0) := common_marginal _ _ _ _ (extension_vertex G sym)
  have a : tv R (refresh R (G.vertex 0))≤sqrt (slack G P/2) := by
    apply tv_refresh
    rw [full_old]
    rw [marg] at givenBound
    have lo := (lemma6_5ab G P hr sym).1
    change nats (push P (G.vertex 0))-_≤nats R-_ at lo
    linarith
  have b := full_close G P hr sym
  refine ⟨a,b,?_⟩
  have t := tv_triangle (refresh R (G.vertex 0)) R (freshIndependent G P)
  rw [tv_symm _ R] at t
  change tv R _≤_ at b
  linarith

theorem lemma6_21 (hr : 3≤r) (sym : G.Symmetric P) :
    tv (tailMix G P) (refresh (tailMix G P) (G.vertex 0))≤sqrt (slack G P/2) := by
  let R := tailMix G P
  have marg : push R (view (G.vertex 0))=push P (G.pair 0 1) := common_marginal _ _ _ _ (tail_pair G P sym)
  have first : push R (G.vertex 0 ∘ Prod.fst)=push P (G.vertex 0) := by rw [←push_comp,tail_old]
  have same : given R Prod.snd (G.vertex 0 ∘ Prod.fst)=h2 G P := by
    change nats (push R (view (G.vertex 0)))-nats (push R (G.vertex 0 ∘ Prod.fst))=_
    rw [first,marg]; rfl
  apply tv_refresh
  change nats (push R Prod.fst)+given R Prod.snd (G.vertex 0 ∘ Prod.fst)-nats R≤_
  rw [same,tail_old]
  linarith [(lemma6_5ab G P hr sym).2]

theorem tail_weights (i : Fin 2) :
    (tailWeights G P).mass i=exp (nats (tailExtension G P i))/∑j,exp (nats (tailExtension G P j)) :=
  (extension_gain P _ (by decide : 0<1) (tail_disjoint G P)).choose_spec.1 i

theorem full_split : fullMix G P=binaryMix ((fullWeights G P).mass 0) ((fullWeights G P).nonneg 0)
    ((fullWeights G P).mass_le_one 0) (extension G P 0) (tailMix G P) := by
  let Z (i : Fin 3) := exp (nats (extension G P i))
  have rel (j : Fin 2) : (1-(fullWeights G P).mass 0)*(tailWeights G P).mass j=(fullWeights G P).mass j.succ := by
    simp only [tail_weights,full_weights,Fin.sum_univ_three,Fin.sum_univ_two,tailExtension]
    change (1-Z 0/(Z 0+Z 1+Z 2))*(Z j.succ/(Z 1+Z 2))=Z j.succ/(Z 0+Z 1+Z 2)
    have p (i : Fin 3) : 0<Z i := exp_pos _
    field_simp [show Z 0+Z 1+Z 2≠0 by positivity,show Z 1+Z 2≠0 by positivity]; ring
  apply Law.ext_mass
  intro z
  simp only [fullMix,mixture_mass,Fin.sum_univ_three,binaryMix,mix,tailMix,Fin.sum_univ_two,tailExtension]
  rw [mul_add,←mul_assoc,rel,←mul_assoc,rel,←add_assoc]
  rfl

theorem lemma6_23 (hr : 3≤r) (sym : G.Symmetric P) :
    tv (extension G P 0) (refresh (extension G P 0) (G.vertex 0))≤
      2*sqrt (slack G P/2)/(fullWeights G P).mass 0 := by
  have pos : 0<(fullWeights G P).mass 0 := by rw [full_weights,Fin.sum_univ_three]; positivity
  have bg := lemma6_21 G P hr sym
  apply proposition6_14 _ _ _ _ pos ((fullWeights G P).mass_le_one 0) bg
  have common : push (extension G P 0) Prod.fst=push (tailMix G P) Prod.fst := by rw [extension_old,tail_old]
  rw [←refresh_mix _ _ _ _ _ common,←full_split]
  exact (lemma6_20 G P hr sym).1

end
end ColorfulKK.Triangle
