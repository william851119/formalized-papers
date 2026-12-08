import ColorfulKK.ExtensionMixture
import ColorfulKK.Triangle

namespace ColorfulKK
open Finset CliquePowers.Entropy EntropyTuran.Mixture Real
open scoped Classical
noncomputable section
variable {Ω V C : Type*} [Fintype Ω] [Fintype V] [Fintype C]

/-- Mixing the unequal-color pair with its diagonal copy gains one unit of
conditional entropy power, as used in the proof of Lemma 6.5(f). -/
theorem distinct_color_power (P : Law Ω) (X : Ω→V) (A B : Ω→C)
    (neq : ∀x,A x≠B x)
    (same : push P (fun x=>(X x,B x))=push P (fun x=>(X x,A x))) :
    log (exp (given P A (fun x=>(X x,B x)))+1)≤given P A X := by
  let U := fun x=>(X x,B x)
  let Z := push P U
  let L : Bool→Law ((V×C)×C) := fun b=>if b then push P (fun x=>(U x,A x)) else push Z (fun v=>(v,v.2))
  have cap : overlapAtMost 1 L := by
    rintro ⟨⟨v,c⟩,d⟩
    apply card_le_one.mpr
    intro i h j hj
    have away (a : 0<(L true).mass ((v,c),d)) : d≠c := by
      obtain ⟨x,e,_⟩ := (push_mass_pos_iff ..).mp a
      have a : A x=d := congrArg Prod.snd e
      have b : B x=c := congrArg (fun z=>(z.1).2) e
      simpa only [←a,←b] using neq x
    have diag (a : 0<(L false).mass ((v,c),d)) : c=d := by
      obtain ⟨x,e,_⟩ := (push_mass_pos_iff ..).mp a
      exact (congrArg (fun z=>(z.1).2) e).symm.trans (congrArg Prod.snd e)
    have hi := (mem_filter.mp h).2
    have hj' := (mem_filter.mp hj).2
    cases i <;> cases j
    · rfl
    · exact ((away hj') (diag hi).symm).elim
    · exact ((away hi) (diag hj').symm).elim
    · rfl
  obtain ⟨w,_,le,_⟩ := extension_gain Z L (by decide : 0<1) cap
  have ident : push Z id=Z := by
    apply Law.ext_mass; intro x
    rw [push_mass,sum_eq_single x] <;> simp_all
  have orig (b) : push (L b) Prod.fst=Z := by cases b <;> simp only [L,Bool.false_eq_true,if_false,if_true,push_comp]; exacts [ident,rfl]
  have common (b) : push (L b) (fun z=>(z.1.1,z.2))=push P (fun x=>(X x,A x)) := by
    cases b
    · change push (push Z (fun v=>(v,v.2))) _=_
      rw [push_comp]
      change push Z id=_
      rw [ident]; exact same
    · rw [show L true = push P (fun x=>(U x,A x)) from rfl,push_comp]; rfl
  have upper := mixture_conditioned Z L orig Prod.fst _ common w
  have hfalse : nats (L false)=nats Z := nats_push_inj Z (fun v=>(v,v.2)) (fun _ _ e=>congrArg Prod.fst e)
  have tail : push Z Prod.fst=push P X := by rw [show Z=push P U from rfl,push_comp]; rfl
  rw [tail] at upper
  rw [Fintype.sum_bool,hfalse,sub_self,exp_zero] at le
  have gain : nats (L true)-nats Z=given P A U := rfl
  rw [gain,Nat.cast_one,one_mul] at le
  have power : exp (given P A U)+1≤exp (given P A X) := by
    exact (by simpa only [one_mul,add_comm] using le : exp (given P A U)+1≤exp (nats (mixture w L)-nats Z)).trans
      (exp_le_exp.mpr upper)
  exact (log_le_iff_le_exp (by positivity)).mpr power

end
end ColorfulKK
