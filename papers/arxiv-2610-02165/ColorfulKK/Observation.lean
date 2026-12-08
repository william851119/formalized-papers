import ColorfulKK.Resampling

namespace ColorfulKK
open Finset CliquePowers.Entropy EntropyTuran.Mixture EntropyTuran.Tents
open scoped Classical
noncomputable section
variable {A T V C : Type*} [Fintype A] [Fintype T] [Fintype V] [Fintype C]

theorem map_row (P : Law A) (K : A→Law V) (f : A→V→C) :
    push (joint P K) (fun z=>(z.1,f z.1 z.2))=joint P (fun x=>push (K x) (f x)) := by
  apply Law.ext_mass
  rintro ⟨a,c⟩
  simp only [push_mass,Fintype.sum_prod_type,Prod.mk.injEq,joint]
  rw [sum_eq_single a]
  · rw [mul_sum]; apply sum_congr rfl; intro b _; by_cases eq : f a b=c <;> simp [eq]
  · intro b _ ne; simp [ne]
  · simp

theorem observe_resample (P : Law A) (t : A→T) (X : A→V) (f : T→V→C) :
    given (resample P t X) (fun z=>f (t z.1) z.2) Prod.fst =
      given P (fun x=>f (t x) (X x)) t := by
  let K := rowLaw P t X
  let L := fun u=>push (K u) (f u)
  have left : push (resample P t X) (fun z=>(z.1,f (t z.1) z.2))=joint P (L ∘ t) :=
    map_row P (K ∘ t) (fun x=>f (t x))
  have row := congrArg (fun R=>push R (fun z=>(z.1,f z.1 z.2))) (resample_pair P t X)
  have source : push P (fun x=>(t x,f (t x) (X x)))=joint (push P t) L := by
    rw [←show joint P (K ∘ t)=resample P t X from rfl,joint_observe,map_row,push_comp] at row
    exact row.symm
  rw [given,given,left,resample_old,source,joint_entropy,joint_entropy]
  simp only [Function.comp_apply,add_sub_cancel_left]
  exact (push_expect P t (fun z=>nats (L z))).symm

theorem observe_resample_law (P : Law A) (t : A→T) (X : A→V) (f : T→V→C) :
    push (resample P t X) (fun z=>(z.1,f (t z.1) z.2))=
    joint P (fun x=>push (rowLaw P t X (t x)) (f (t x))) :=
  map_row P (fun a=>rowLaw P t X (t a)) (fun a=>f (t a))

end
end ColorfulKK
