import ColorfulKK.Basic
import CliquePowers.EntropyConditionalLaw
import Mathlib.Algebra.BigOperators.Field

namespace ColorfulKK
open CliquePowers.Entropy EntropyTuran.Mixture EntropyTuran.Tents Finset Real
open scoped Classical
noncomputable section
variable {Ω T V : Type*} [Fintype Ω] [Fintype T] [Fintype V]

/-- The row law for a fresh observation after fixing the conditioning coordinates.
At an impossible observation, the value of the row does not affect the joint law. -/
def rowLaw (P : Law Ω) (look : Ω→T) (X : Ω→V) (u : T) : Law V :=
  if h : 0<(push P look).mass u then
    { mass := fun v=>(push P (fun a=>(look a,X a))).mass (u,v)/(push P look).mass u
      nonneg := fun v=>div_nonneg ((push P _).nonneg _) h.le
      total := by rw [←Finset.sum_div,←fst_mass,push_comp]; exact div_self h.ne' }
  else push P X

def resample (P : Law Ω) (look : Ω→T) (X : Ω→V) : Law (Ω×V) :=
  joint P fun a=>rowLaw P look X (look a)

theorem resample_mass (P : Law Ω) (look : Ω→T) (X : Ω→V) (a : Ω) (v : V) :
    (resample P look X).mass (a,v)=P.mass a*
      ((push P (fun b=>(look b,X b))).mass (look a,v)/(push P look).mass (look a)) := by
  rcases (P.nonneg a).eq_or_lt with hz|pos
  · simp [resample,joint,←hz]
  · simp [resample,joint,rowLaw,push_mass_pos_of P look pos]

theorem resample_old (P : Law Ω) (look : Ω→T) (X : Ω→V) :
    push (resample P look X) Prod.fst=P := joint_fst ..

theorem joint_observe (P : Law Ω) (look : Ω→T) (K : T→Law V) :
    push (joint P (K ∘ look)) (fun z=>(look z.1,z.2))=joint (push P look) K := by
  apply Law.ext_mass
  rintro ⟨u,v⟩
  simp only [push_mass,Fintype.sum_prod_type,Prod.mk.injEq,joint,sum_mul,Function.comp_apply]
  apply sum_congr rfl
  intro b _
  by_cases h : look b=u <;> simp [h]

theorem resample_pair (P : Law Ω) (look : Ω→T) (X : Ω→V) :
    push (resample P look X) (fun z=>(look z.1,z.2))=push P (fun b=>(look b,X b)) := by
  unfold resample
  exact (joint_observe P look (rowLaw P look X)).trans (by
    apply Law.ext_mass
    rintro ⟨u,v⟩
    let D := push P look
    let Q := push P (fun b=>(look b,X b))
    change D.mass u*(rowLaw P look X u).mass v=Q.mass (u,v)
    rcases (D.nonneg u).eq_or_lt with hz|pos
    · have le := single_le_sum (s:=univ) (f:=fun y=>Q.mass (u,y)) (fun y _=>Q.nonneg _) (mem_univ v)
      have tot : ∑y,Q.mass (u,y)=D.mass u := by rw [←fst_mass]; unfold Q D; rw [push_comp]; rfl
      rw [←hz,zero_mul]
      exact le_antisymm (Q.nonneg _) (le.trans (tot.trans hz.symm).le)
    · have row : (rowLaw P look X u).mass v=Q.mass (u,v)/D.mass u := by rw [rowLaw,dif_pos pos]
      rw [row]; field_simp)

theorem resample_marginal (P : Law Ω) (look : Ω→T) (X : Ω→V) :
    push (resample P look X) Prod.snd=push P X := by
  have eq := congrArg (fun R=>push R Prod.snd) (resample_pair P look X)
  simpa only [push_comp,Function.comp_def] using eq

theorem resample_entropy (P : Law Ω) (look : Ω→T) (X : Ω→V) :
    nats (resample P look X)=nats P+given P X look := by
  rw [resample,joint_entropy,given_eq_average,←push_expect P look (fun u=>nats (rowLaw P look X u))]
  congr 1
  apply sum_congr rfl
  intro u _
  rcases ((push P look).nonneg u).eq_or_lt with hz|pos
  · simp [←hz]
  · simp [rowLaw,pos,nats,givenAt]

theorem resample_pos_iff (P : Law Ω) (look : Ω→T) (X : Ω→V) (a : Ω) (v : V) :
    0<(resample P look X).mass (a,v) ↔ 0<P.mass a ∧ ∃ b,0<P.mass b ∧ look a=look b ∧ X b=v := by
  rw [resample_mass]
  constructor
  · intro h
    have positive := pos_of_mul_pos_left h (div_nonneg ((push P _).nonneg _) ((push P _).nonneg _))
    have numerator := (div_pos_iff_of_pos_right (push_mass_pos_of P look positive)).mp
      (pos_of_mul_pos_right h (P.nonneg _))
    obtain ⟨b,e,pb⟩ := (push_mass_pos_iff ..).mp numerator
    exact ⟨positive,b,pb,(congrArg Prod.fst e).symm,congrArg Prod.snd e⟩
  · rintro ⟨pa,b,pb,hx,hv⟩
    apply mul_pos pa (div_pos _ (push_mass_pos_of P look pa))
    exact (push_mass_pos_iff ..).mpr ⟨b,Prod.ext hx.symm hv,pb⟩

end
end ColorfulKK
