import EntropyTuran.Mixture

namespace EntropyTuran.Tree
open CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {V Ω : Type*} [Fintype V] [Fintype Ω] (P : Law (V×V))

/-- The conditional law of the child at a prescribed parent. A parent of mass
zero can be assigned any transition law. -/
def transition (v : V) : Law V :=
  if h : 0<(push P Prod.fst).mass v then
    ⟨fun u=>P.mass (v,u)/(push P Prod.fst).mass v,
      fun u=>div_nonneg (P.nonneg _) h.le,by
        simp only [div_eq_mul_inv,←sum_mul,←fst_mass]; exact mul_inv_cancel₀ h.ne'⟩
  else uniform {v} (singleton_nonempty _)

theorem reconstruct : Mixture.joint (push P Prod.fst) (transition P) = P := by
  apply Law.ext_mass
  rintro ⟨v,u⟩
  change (push P Prod.fst).mass v*(transition P v).mass u=P.mass (v,u)
  by_cases live : 0<(push P Prod.fst).mass v
  · simp only [transition,dif_pos live]
    field_simp
  · have zero := le_antisymm (not_lt.mp live) ((push P Prod.fst).nonneg v)
    have qzero : P.mass (v,u)=0 := le_antisymm (le_of_not_gt fun g=>live (push_mass_pos_of P Prod.fst g)) (P.nonneg _)
    simp [zero,qzero]

theorem marginal_stationary (symm : push P Prod.swap=P) : push P Prod.snd=push P Prod.fst := by
  calc
    _ = push (push P Prod.swap) Prod.fst := (push_comp P Prod.swap Prod.fst).symm
    _ = _ := by rw [symm]

def attach (Q : Law Ω) (atParent : Ω→V) : Law (Ω×V) :=
  Mixture.joint Q (fun w=>transition P (atParent w))

theorem attach_old (Q : Law Ω) (f : Ω→V) : push (attach P Q f) Prod.fst=Q := by
  apply Law.ext_mass; intro w
  rw [fst_mass]
  change (∑v,Q.mass w*(transition P (f w)).mass v)=Q.mass w
  rw [←mul_sum,Law.total,mul_one]

theorem attach_pair (Q : Law Ω) (f : Ω→V) (marg : push Q f=push P Prod.fst) :
    push (attach P Q f) (fun w=>(f w.1,w.2))=P := by
  apply Law.ext_mass; rintro ⟨v,u⟩
  rw [push_mass,Fintype.sum_prod_type]
  have row (w : Ω) : (∑y : V,if (f w,y)=(v,u) then (attach P Q f).mass (w,y) else 0)=
      (if f w=v then Q.mass w else 0)*(transition P v).mass u := by
    by_cases h : f w=v <;> simp [attach,Mixture.joint,h]
  simp only [row,←sum_mul,←push_mass,marg]
  exact congrArg (fun L=>L.mass (v,u)) (reconstruct P)

theorem attach_entropy (Q : Law Ω) (f : Ω→V) (marg : push Q f=push P Prod.fst) :
    nats (attach P Q f)=nats Q+given P Prod.snd Prod.fst := by
  have old : nats P=nats (push P Prod.fst)+∑v,(push P Prod.fst).mass v*nats (transition P v) := by
    rw [←Mixture.joint_entropy,reconstruct]
  have idlaw : push P (fun a=>(Prod.fst a,Prod.snd a))=P := by
    apply Law.ext_mass; intro z; simp [push_mass]
  rw [attach,Mixture.joint_entropy,given,idlaw,old,add_sub_cancel_left,←marg,push_expect]

end
end EntropyTuran.Tree
