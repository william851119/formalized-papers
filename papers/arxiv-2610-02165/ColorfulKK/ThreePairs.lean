import ColorfulKK.ThreeResample

namespace ColorfulKK.ThreeColors
open CliquePowers CliquePowers.Entropy EntropyTuran.Mixture EntropyTuran.Tents Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Graph V 3)

def seen (i : Fin 3) (z : Ω G×V) := (G.vertex (prev i) z.1,z.2)
def triple (i : Fin 3) (a : Ω G) := (G.pair (prev i) i a,G.vertex (next i) a)

private theorem joinable (P : Law (Ω G)) (i : Fin 3) :
    push (firstLaw G P i) (seen G i)=push (push P (triple G i)) Prod.fst := by
  rw [push_comp]
  exact first_pair G P i

/-- The last vertex is sampled conditionally on the old predecessor and the
first resampled vertex. -/
def secondLaw (P : Law (Ω G)) (i : Fin 3) :=
  (glue (firstLaw G P i) (seen G i) (push P (triple G i)) (joinable G P i)).choose

theorem second_spec (P : Law (Ω G)) (i : Fin 3) :
    push (secondLaw G P i) Prod.fst=firstLaw G P i ∧
    push (secondLaw G P i) (fun z=>(seen G i z.1,z.2))=push P (triple G i) ∧
    nats (secondLaw G P i)=nats (firstLaw G P i)+nats (push P (triple G i))-nats (push (firstLaw G P i) (seen G i)) :=
  (glue (firstLaw G P i) (seen G i) (push P (triple G i)) (joinable G P i)).choose_spec

theorem second_entropy (P : Law (Ω G)) (sym : G.Symmetric P) (i : Fin 3) :
    nats (secondLaw G P i)=nats (firstLaw G P i)+Triangle.h3 G P := by
  have hm : push (firstLaw G P i) (seen G i)=push P (G.pair 0 1) :=
    (first_pair G P i).trans (G.pair_symmetric sym (prev_ne_self i) (by decide))
  rw [(second_spec G P i).2.2,hm,nats_push_inj P (triple G i) (joint_distinguishes G i),Triangle.h3,Triangle.given_rest]
  change _=_+(nats P-nats (push P (G.pair 0 1)))
  ring

def arrange (s : Bool) (z : (Ω G×V)×V) : Ω G×(V×V) :=
  (z.1.1,if s then (z.2,z.1.2) else (z.1.2,z.2))

omit [DecidableEq V] in
theorem arrange_injective (s : Bool) : Function.Injective (arrange G s) := by
  rintro ⟨⟨x,y⟩,z⟩ ⟨⟨x',y'⟩,z'⟩ h
  cases s <;> simpa [arrange,and_assoc,and_left_comm,and_comm] using h

def output (P : Law (Ω G)) (s : Fin 3×Bool) := push (secondLaw G P s.1) (arrange G s.2)

theorem output_entropy (P : Law (Ω G)) (sym : G.Symmetric P) (s : Fin 3×Bool) :
    nats P+2*Triangle.h3 G P-log 2≤nats (output G P s) := by
  rw [output,nats_push_inj _ _ (arrange_injective G s.2),second_entropy G P sym s.1]
  linarith [first_entropy G P sym s.1]

theorem output_old (P : Law (Ω G)) (s : Fin 3×Bool) : push (output G P s) Prod.fst=P := by
  have e := congrArg (fun L=>push L Prod.fst) (second_spec G P s.1).1
  change push (push (secondLaw G P s.1) _) _=_
  rw [push_comp]
  exact (show push (secondLaw G P s.1) (Prod.fst ∘ Prod.fst)=push (firstLaw G P s.1) Prod.fst from
    (push_comp ..).symm.trans e).trans (resample_old ..)

theorem output_pair (P : Law (Ω G)) (sym : G.Symmetric P) (s : Fin 3×Bool) :
    push (output G P s) Prod.snd=push P (G.pair 0 1) := by
  obtain ⟨i,b⟩ := s
  have h := (second_spec G P i).2.1
  cases b
  · have e := congrArg (fun L=>push L (fun z : (V×V)×V=>(z.1.2,z.2))) h
    simp only [push_comp,Function.comp_def] at e
    rw [output,push_comp]
    exact e.trans (G.pair_symmetric sym (next_ne_self i).symm (by decide))
  · have e := congrArg (fun L=>push L (fun z : (V×V)×V=>(z.2,z.1.2))) h
    simp only [push_comp,Function.comp_def] at e
    rw [output,push_comp]
    exact e.trans (G.pair_symmetric sym (next_ne_self i) (by decide))

end
end ColorfulKK.ThreeColors
