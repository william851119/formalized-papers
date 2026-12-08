import ColorfulKK.Refresh

namespace ColorfulKK
open CliquePowers.Entropy EntropyTuran.Tents EntropyTuran.Mixture Finset Real
open scoped Classical
noncomputable section
variable {A T X Y : Type*} [Fintype A] [Fintype T] [Fintype X] [Fintype Y]

theorem redraw_mass (P : Law A) (t : A→T) (a b : A) :
    (resample P t id).mass (a,b)=if t b=t a then P.mass a*P.mass b/(push P t).mass (t a) else 0 := by
  rw [resample_mass]
  have numerator : (push P (fun x=>(t x,id x))).mass (t a,b)=if t b=t a then P.mass b else 0 := by
    simp only [push_mass,Prod.mk.injEq,id_eq]
    rw [sum_eq_single b]
    · simp
    · intro c _ ne; simp [ne]
    · simp
  rw [numerator]
  split <;> simp_all [mul_div_assoc]

theorem redraw_reversible (P : Law A) (t : A→T) : push (resample P t id) Prod.swap=resample P t id := by
  apply Law.ext_mass; rintro ⟨a,b⟩
  rw [show (push (resample P t id) Prod.swap).mass (a,b)=(resample P t id).mass (b,a) by
    simp [push_mass,Fintype.sum_prod_type,Prod.mk.injEq,and_comm,ite_and]]
  rw [redraw_mass,redraw_mass]
  by_cases h : t a=t b <;> simp [h,eq_comm (a:=t b) (b:=t a),mul_comm]

/-- Return the old sample from the same observation after drawing a new sample.
The symmetric joint law ensures the returned sample has its true conditional law. -/
theorem redraw_project (P : Law A) (t : A→T) (v : A→Y) :
    push (resample P t id) (fun z=>(z.2,v z.1))=resample P t v := by
  let f (z : A×A) := (z.1,v z.2)
  change push _ (f ∘ Prod.swap)=_
  rw [←push_comp,redraw_reversible]
  apply Law.ext_mass; rintro ⟨a,y⟩
  simp only [push_mass,Fintype.sum_prod_type,f,Prod.mk.injEq]
  rw [sum_eq_single a]
  · simp only [true_and]
    simp_rw [redraw_mass]
    rw [resample_mass]
    simp only [push_mass,Prod.mk.injEq]
    rw [←mul_div_assoc,Finset.mul_sum,Finset.sum_div]
    apply sum_congr rfl
    intro b _
    by_cases eq : t b=t a <;> by_cases ey : v b=y <;> simp [eq,ey]
  · intro b _ ne; simp [ne]
  · simp

theorem push_draw_relabel (P : Law A) (t : A→T) (v : A→X) (f : A→A) (pres : push P f=P) :
    push (joint P (fun b=>rowLaw P t id (t (f b)))) (fun z=>(z.2,v (f z.1)))=resample P t v := by
  let g (z : A×A) := (z.2,v z.1)
  let K := fun b=>rowLaw P t id (t b)
  calc
    _ = push (push (joint P (K ∘ f)) (fun z=>(f z.1,z.2))) g := by rw [push_comp]; rfl
    _ = push (resample P t id) g := by rw [joint_observe,pres]; rfl
    _ = _ := redraw_project P t v

/-- Append an old sample conditionally on the full new state, then retain its
specified observed vertex and the companion. -/
def appendOld (R : Law (A×Y)) (K : A→Law T) (v : A→X) :=
  push (joint R (fun z=>K z.1)) (fun z=>((z.2,v z.1.1),z.1.2))

theorem appendOld_contraction (R S : Law (A×Y)) (K : A→Law T) (v : A→X) :
    tv (appendOld R K v) (appendOld S K v)≤tv R S :=
  (tv_push _ _ _).trans (tv_common_kernel R S (fun z=>K z.1)).le

theorem appendOld_vertex (P : Law A) (K : A→Law T) (v : A→X) (J : X→Law Y) :
    appendOld (joint P (J ∘ v)) K v =
    joint (push (joint P K) (fun z=>(z.2,v z.1))) (fun z=>J z.2) := by
  apply Law.ext_mass; rintro ⟨⟨t,x⟩,y⟩
  simp only [appendOld,push_mass,Fintype.sum_prod_type,Prod.mk.injEq,joint,Function.comp_apply,sum_mul]
  apply sum_congr rfl; intro a _
  by_cases eq : v a=x
  · simp [eq,mul_assoc,mul_left_comm,mul_comm,and_comm,ite_and]
  · simp [eq]

end
end ColorfulKK
