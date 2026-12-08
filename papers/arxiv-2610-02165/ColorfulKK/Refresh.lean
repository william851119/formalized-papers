import ColorfulKK.EntropyVariation
import ColorfulKK.MixtureVariation

namespace ColorfulKK
open Finset CliquePowers.Entropy EntropyTuran.Mixture EntropyTuran.Tents
open scoped Classical
noncomputable section
variable {X Y U : Type*} [Fintype X] [Fintype Y] [Fintype U]

def view (t : X→U) (z : X×Y) := (t z.1,z.2)
def refresh (R : Law (X×Y)) (t : X→U) := joint (push R Prod.fst) (rowLaw R (t ∘ Prod.fst) Prod.snd ∘ t)

theorem refresh_view (R : Law (X×Y)) (t : X→U) :
    push R (view t)=joint (push (push R Prod.fst) t) (rowLaw R (t ∘ Prod.fst) Prod.snd) := by
  have h := joint_observe R (t ∘ Prod.fst) (rowLaw R (t ∘ Prod.fst) Prod.snd)
  rw [push_comp]
  exact (resample_pair R (t ∘ Prod.fst) Prod.snd).symm.trans h

theorem refresh_mass (R : Law (X×Y)) (t : X→U) (x : X) (y : Y) :
    (refresh R t).mass (x,y)=(push R Prod.fst).mass x*((push R (view t)).mass (t x,y)/(push (push R Prod.fst) t).mass (t x)) := by
  let P := push R Prod.fst
  rcases (P.nonneg x).eq_or_lt with z|pos
  · change P.mass x*_ = P.mass x*_; simp [←z]
  · have vv := push_mass_pos_of P t pos
    rw [push_comp] at vv ⊢
    simp only [refresh,joint,Function.comp_apply,rowLaw,dif_pos vv]
    rfl

theorem refresh_entropy (R : Law (X×Y)) (t : X→U) :
    nats (refresh R t)=nats (push R Prod.fst)+given R Prod.snd (t ∘ Prod.fst) := by
  let K := rowLaw R (t ∘ Prod.fst) Prod.snd
  have res := resample_entropy R (t ∘ Prod.fst) Prod.snd
  rw [resample,joint_entropy] at res
  change nats R+∑z,R.mass z*nats (K (t z.1))=_ at res
  rw [refresh,joint_entropy]
  congr 1
  exact (push_expect R Prod.fst (fun x=>nats (K (t x)))).trans (add_left_cancel res)

theorem tv_refresh (R : Law (X×Y)) (t : X→U) {ε : ℝ}
    (gap : nats (push R Prod.fst)+given R Prod.snd (t ∘ Prod.fst)-nats R≤ε) :
    tv R (refresh R t)≤Real.sqrt (ε/2) := by
  apply corollary6_10 R (push R Prod.fst) t _ rfl (refresh_view R t)
  rwa [←refresh_entropy] at gap

theorem refresh_mix (A B : Law (X×Y)) (t : X→U) {p : ℝ} (lo : 0≤p) (hi : p≤1)
    (common : push A Prod.fst=push B Prod.fst) :
    refresh (binaryMix p lo hi A B) t = binaryMix p lo hi (refresh A t) (refresh B t) := by
  have marginal : push (binaryMix p lo hi A B) Prod.fst=push B Prod.fst := by
    rw [binaryMix,push_mix,common,mix_self]
  apply Law.ext_mass
  rintro ⟨x,y⟩
  rw [refresh_mass,marginal,binaryMix,push_mix]
  change _*(((p*(_ : ℝ)+(1-p)*_)/_)) = p*(refresh A t).mass (x,y)+(1-p)*(refresh B t).mass (x,y)
  rw [refresh_mass,refresh_mass,common]
  ring

theorem tv_independent (R : Law (X×Y)) {ε : ℝ} (gap : nats (push R Prod.fst)+nats (push R Prod.snd)-nats R≤ε) :
    tv R (joint (push R Prod.fst) (fun _=>push R Prod.snd))≤Real.sqrt (ε/2) := by
  let t (_ : X) := ()
  let K (_ : Unit) := push R Prod.snd
  have map : push R (view t)=joint (push (push R Prod.fst) t) K := by
    apply Law.ext_mass
    rintro ⟨⟨⟩,y⟩
    have one (M : Law X) : (push M t).mass ()=1 := by simp [push_mass,t,M.total]
    change (push R (fun z=>((),z.2))).mass ((),y)=(push (push R Prod.fst) t).mass ()*(push R Prod.snd).mass y
    rw [one,one_mul]
    simp [push_mass,Fintype.sum_prod_type]
  apply corollary6_10 R (push R Prod.fst) t K rfl map
  simpa [joint_entropy,K,Function.comp_def,←sum_mul,Law.total] using gap

end
end ColorfulKK
