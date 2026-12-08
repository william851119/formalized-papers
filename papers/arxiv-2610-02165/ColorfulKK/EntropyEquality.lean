import ColorfulKK.Resampling

namespace ColorfulKK.Entropy
open CliquePowers.Entropy EntropyTuran.Mixture Finset Real
open scoped Classical
noncomputable section
variable {Ω X Y T : Type*} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype T]

def Independent (P : Law Ω) (x : Ω→X) (y : Ω→Y) :=
  ∀ a b,(push P (fun s=>(x s,y s))).mass (a,b)=(push P x).mass a*(push P y).mass b

/-- The conditional law of Y given T suffices to reconstruct the joint law of
(T,X,Y) from that of (T,X). At null conditioning values both sides vanish. -/
def CondIndependent (P : Law Ω) (x : Ω→X) (y : Ω→Y) (t : Ω→T) :=
  ∀ u a b,(push P (fun s=>((t s,x s),y s))).mass ((u,a),b)=
    (push P (fun s=>(t s,x s))).mass (u,a)*(rowLaw P t y u).mass b

theorem proposition2_5_pair (P : Law Ω) (x : Ω→X) (y : Ω→Y) :
    nats (push P (fun s=>(x s,y s)))≤nats (push P x)+nats (push P y) ∧
    (nats (push P (fun s=>(x s,y s)))=nats (push P x)+nats (push P y) ↔ Independent P x y) := by
  let f (s : Ω) := (x s,y s)
  let Q := independentPair (push P x) (push P y)
  have g := gibbs (push P f) Q (fun z hz=>by
    obtain ⟨s,rfl,hs⟩ := (push_mass_pos_iff ..).mp hz
    exact mul_pos (push_mass_pos_of P x hs) (push_mass_pos_of P y hs))
  have point (s : Ω) : P.mass s*log (Q.mass (f s)) =
      P.mass s*log ((push P x).mass (x s))+P.mass s*log ((push P y).mass (y s)) := by
    rcases (P.nonneg s).eq_or_lt with null|pos
    · simp [←null]
    · change _*log (_*_)=_
      rw [log_mul (push_mass_pos_of P x pos).ne' (push_mass_pos_of P y pos).ne',mul_add]
  have cross : -(∑z,(push P f).mass z*log (Q.mass z))=nats (push P x)+nats (push P y) := by
    rw [push_expect P f (fun z=>log (Q.mass z))]
    simp_rw [point]
    rw [sum_add_distrib,nats_push,nats_push]; ring
  rw [cross] at g
  exact ⟨g.1,g.2.trans ⟨fun h a b=>h (a,b),fun h z=>h z.1 z.2⟩⟩

theorem proposition2_5_conditional (P : Law Ω) (x : Ω→X) (y : Ω→Y) (t : Ω→T) :
    given P (fun s=>(x s,y s)) t≤given P x t+given P y t ∧
    (given P (fun s=>(x s,y s)) t=given P x t+given P y t ↔ CondIndependent P x y t) := by
  let A := push P (fun s=>(t s,x s))
  let B := push P (fun s=>(t s,y s))
  let D := push P t
  let f (s : Ω) := ((t s,x s),y s)
  let Q := joint A (rowLaw P t y ∘ Prod.fst)
  have at_pos (s : Ω) (hs : 0<P.mass s) : Q.mass (f s)=A.mass (t s,x s)*(B.mass (t s,y s)/D.mass (t s)) := by
    simp [Q,joint,rowLaw,push_mass_pos_of P t hs,f,A,B,D]
  have g := gibbs (push P f) Q (fun z hz=>by
    obtain ⟨s,rfl,hs⟩ := (push_mass_pos_iff ..).mp hz
    rw [at_pos s hs]
    exact mul_pos (push_mass_pos_of P _ hs) (div_pos (push_mass_pos_of P _ hs) (push_mass_pos_of P _ hs)))
  have point (s : Ω) : P.mass s*log (Q.mass (f s)) =
      P.mass s*log (A.mass (t s,x s))+P.mass s*log (B.mass (t s,y s))-P.mass s*log (D.mass (t s)) := by
    rcases (P.nonneg s).eq_or_lt with null|pos
    · simp [←null]
    · have ap : 0<A.mass (t s,x s) := push_mass_pos_of P _ pos
      have bp : 0<B.mass (t s,y s) := push_mass_pos_of P _ pos
      have dp : 0<D.mass (t s) := push_mass_pos_of P _ pos
      rw [at_pos s pos,log_mul ap.ne' (div_pos bp dp).ne',log_div bp.ne' dp.ne']; ring
  have cross : -(∑z,(push P f).mass z*log (Q.mass z))=nats A+nats B-nats D := by
    rw [push_expect P f (fun z=>log (Q.mass z))]
    simp_rw [point]
    rw [sum_sub_distrib,sum_add_distrib]
    simp only [A,B,D,nats_push]
    ring
  have assoc := nats_fibers P (fun s=>(t s,(x s,y s))) f
    (by intro a b; simp [f,and_assoc])
  rw [cross] at g
  have gi : (∀z,(push P f).mass z=Q.mass z) ↔ CondIndependent P x y t :=
    ⟨fun h u a b=>h ((u,a),b),fun h z=>h z.1.1 z.1.2 z.2⟩
  change nats _-nats D≤(nats A-nats D)+(nats B-nats D) ∧
    (nats _-nats D=(nats A-nats D)+(nats B-nats D) ↔ _)
  rw [assoc,←gi,←g.2]
  constructor
  · linarith [g.1]
  · constructor <;> intro h <;> linarith

theorem proposition2_6_pair (P : Law Ω) (x : Ω→X) (y : Ω→Y) :
    given P y x≤nats (push P y) ∧ (given P y x=nats (push P y) ↔ Independent P x y) := by
  have b := proposition2_5_pair P x y
  rw [←b.2,given]
  constructor
  · linarith [b.1]
  · constructor <;> intro h <;> linarith

theorem proposition2_6_conditional (P : Law Ω) (x : Ω→X) (y : Ω→Y) (t : Ω→T) :
    given P y (fun s=>(t s,x s))≤given P y t ∧
    (given P y (fun s=>(t s,x s))=given P y t ↔ CondIndependent P x y t) := by
  have assoc := nats_fibers P (fun s=>(t s,(x s,y s))) (fun s=>((t s,x s),y s))
    (by intro a b; simp [and_assoc])
  have b := proposition2_5_conditional P x y t
  rw [←b.2]
  simp only [given,assoc] at *
  constructor
  · linarith [b.1]
  · constructor <;> intro h <;> linarith

theorem proposition2_7 (P : Law Ω) (x : Ω→X) (f : X→Y) : given P (f ∘ x) x=0 := by
  simp only [given,Function.comp_apply]
  rw [nats_fibers P (fun s=>(x s,f (x s))) x (by intro a b; simp [Prod.mk.injEq]; exact fun h=>congrArg f h)]
  simp

end
end ColorfulKK.Entropy
