import ColorfulKK.MaximalCoupling

namespace ColorfulKK
open Finset CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

set_option maxHeartbeats 600000 in
/-- Lift a prescribed maximal coupling of the centers, preserving it exactly,
to a maximal coupling of the full pairs. -/
theorem lemma6_17 (P Q : Law (X×Y)) (B : Law (X×X))
    (base : Couples B (push P Prod.fst) (push Q Prod.fst))
    (maximal : mismatch B=tv (push P Prod.fst) (push Q Prod.fst)) :
    ∃ J : Law ((X×Y)×(X×Y)),Couples J P Q ∧ mismatch J=tv P Q ∧
      push J (fun z=>(z.1.1,z.2.1))=B := by
  let d := diagonal P Q
  let s (x : X) := ∑y,d (x,y)
  let u (x : X) (y : Y) := P.mass (x,y)-d (x,y)
  let v (x : X) (y : Y) := Q.mass (x,y)-d (x,y)
  have u0 (x : X) (y : Y) : 0≤u x y := sub_nonneg.mpr (min_le_left ..)
  have v0 (x : X) (y : Y) : 0≤v x y := sub_nonneg.mpr (min_le_right ..)
  let K (x : X) := normalized (u x) (u0 x) (push P Prod.snd)
  let L (x : X) := normalized (v x) (v0 x) (push Q Prod.snd)
  let rem (x x' : X) := B.mass (x,x')-(if x=x' then s x else 0)
  have ds (x : X) : s x≤B.mass (x,x) := by
    rw [(base.maximal_iff.mp maximal) x]
    apply le_min
    · rw [fst_mass]; exact sum_le_sum fun y _=>min_le_left ..
    · rw [fst_mass]; exact sum_le_sum fun y _=>min_le_right ..
  have rem0 (x x' : X) : 0≤rem x x' := by
    by_cases eq : x=x'
    · subst x'; simpa [rem] using ds x
    · simp [rem,eq,B.nonneg]
  have row (x : X) : ∑z,rem x z=∑y,u x y := by
    have norm := congrArg (fun T : Law X=>T.mass x) base.1
    simp only [fst_mass] at norm
    simp [rem,u,sum_sub_distrib,s,norm]
  have col (x : X) : ∑z,rem z x=∑y,v x y := by
    have norm := congrArg (fun T : Law X=>T.mass x) base.2
    simp only [fst_mass,snd_mass] at norm
    simp [rem,v,sum_sub_distrib,s,norm]
  let m (z z' : X×Y) := (if z=z' then d z else 0)+rem z.1 z'.1*(K z.1).mass z.2*(L z'.1).mass z'.2
  have positive (z z' : X×Y) : 0≤m z z' := add_nonneg
    (by split <;> first | exact le_min (P.nonneg _) (Q.nonneg _) | exact le_rfl)
    (mul_nonneg (mul_nonneg (rem0 ..) ((K _).nonneg _)) ((L _).nonneg _))
  have first (z : X×Y) : ∑z',m z z'=P.mass z := by
    obtain ⟨x,y⟩ := z
    simp only [m,sum_add_distrib]
    rw [Fintype.sum_prod_type (f:=fun z' : X×Y=>rem x z'.1*(K x).mass y*(L z'.1).mass z'.2)]
    simp [←mul_sum,Law.total,←sum_mul,row,K,normalized_mass]
    simp [u]
  have second (z : X×Y) : ∑z',m z' z=Q.mass z := by
    obtain ⟨x,y⟩ := z
    simp only [m,sum_add_distrib]
    rw [Fintype.sum_prod_type (f:=fun z' : X×Y=>rem z'.1 x*(K z'.1).mass z'.2*(L x).mass y)]
    simp [←sum_mul,←mul_sum,Law.total,col,L,normalized_mass]
    simp [v]
  let J : Law ((X×Y)×(X×Y)) := ⟨fun z=>m z.1 z.2,fun z=>positive ..,by
    rw [Fintype.sum_prod_type]; simpa only [first] using P.total⟩
  have joint : Couples J P Q := ⟨Law.ext_mass (fun z=>(fst_mass J z).trans (first z)),
    Law.ext_mass (fun z=>(snd_mass J z).trans (second z))⟩
  refine ⟨J,joint,joint.maximal_iff.mpr (fun z=>le_antisymm (joint.diagonal_le z) ?_),?_⟩
  · change d z≤m z z
    simp [m,mul_nonneg (mul_nonneg (rem0 ..) ((K _).nonneg _)) ((L _).nonneg _)]
  · apply Law.ext_mass
    rintro ⟨x,x'⟩
    rw [push_mass,Fintype.sum_prod_type]
    change (∑z : X×Y,∑z' : X×Y,if (z.1,z'.1)=(x,x') then m z z' else 0)=B.mass (x,x')
    simp [Fintype.sum_prod_type,ite_and]
    by_cases eq : x=x'
    · subst x'
      simp [m,sum_add_distrib,←mul_sum,Law.total,rem,s]
    · simp [m,eq,←mul_sum,Law.total,rem]

end
end ColorfulKK
