import ColorfulKK.StabilityModels

namespace ColorfulKK
open CliquePowers.Entropy EntropyTuran.Tents EntropyTuran.Mixture Finset Real
open scoped Classical
noncomputable section
variable {A U O V : Type*} [Fintype A] [Fintype U] [Fintype O] [Fintype V]

def mean (P : Law A) (f : A→ℝ) := ∑a,P.mass a*f a

theorem mean_push (P : Law A) (f : A→U) (g : U→ℝ) : mean (push P f) g=mean P (g ∘ f) := push_expect ..
theorem mean_joint (P : Law A) (K : A→Law U) (f : A×U→ℝ) :
    mean (joint P K) f=mean P (fun a=>mean (K a) (fun u=>f (a,u))) := by
  simp [mean,Fintype.sum_prod_type,joint,mul_assoc,mul_sum]

theorem mean_mixture (P : Law A) (K : A→Law U) (f : U→ℝ) :
    mean (mixture P K) f=mean P (fun a=>mean (K a) f) := by
  rw [mixture,mean_push,mean_joint]; rfl

theorem law_ext_mean {P Q : Law A} (h : ∀f : A→ℝ,mean P f=mean Q f) : P=Q := by
  apply Law.ext_mass; intro x
  simpa [mean] using h (fun y=>if y=x then 1 else 0)

theorem mean_swap (P : Law A) (Q : Law U) (f : A→U→ℝ) :
    mean P (fun a=>mean Q (f a))=mean Q (fun u=>mean P (fun a=>f a u)) := by
  simp only [mean,mul_sum]; rw [sum_comm]; simp only [mul_left_comm]

theorem mean_congr_pos (P : Law A) {f g : A→ℝ} (h : ∀a,0<P.mass a→f a=g a) : mean P f=mean P g := by
  apply sum_congr rfl; intro a _
  rcases (P.nonneg a).eq_or_lt with z|p
  · simp [←z]
  · rw [h a p]

def pairedRow (D : U→Law V) (ak : O×U) :=
  push (Stability.iid2 (D ak.2) (D ak.2)) (fun yz=>((ak.1,yz.1),yz.2))

/-- The old sample is drawn from its row given the refined observation. At a
fixed refined observation, the two newly sampled vertices are independent
copies of one row law. -/
theorem fiber_pair_mixture (P : Law A) (u : A→U) (v : A→V) (K : U→Law O)
    (key : O→V→U) (valid : ∀a,0<P.mass a→∀o,0<(K (u a)).mass o→key o (v a)=u a) :
    appendOld (resample P u v) (K ∘ u) v =
    mixture (push (joint P (K ∘ u)) (fun z=>(z.2,key z.2 (v z.1)))) (pairedRow (rowLaw P u v)) := by
  let D := rowLaw P u v
  let base := push P u
  have observed : push P (fun a=>(u a,v a))=joint base D := (resample_pair P u v).symm.trans (joint_observe P u D)
  apply law_ext_mean; intro f
  rw [appendOld,mean_push,mean_joint, resample,mean_joint,mean_mixture,mean_push,mean_joint]
  let T (k : U) (y : V) := mean (D k) (fun z=>mean (K k) (fun o=>f ((o,y),z)))
  have left : mean P (fun a=>T (u a) (v a))=mean base (fun k=>mean (D k) (T k)) := by
    change mean P ((fun z : U×V=>T z.1 z.2) ∘ (fun a=>(u a,v a)))=_
    rw [←mean_push,observed,mean_joint]
  change mean P (fun a=>T (u a) (v a))=_
  rw [left]
  let L (k : U) := mean (K k) (fun o=>mean (D k) (fun y=>mean (D k) (fun z=>f ((o,y),z))))
  have reorder : mean base (fun k=>mean (D k) (T k))=mean base L := by
    apply mean_congr_pos; intro k _
    unfold T L
    calc
      _ = mean (D k) (fun y=>mean (K k) (fun o=>mean (D k) (fun z=>f ((o,y),z)))) := by
        apply mean_congr_pos; intro y _; apply mean_swap
      _ = _ := mean_swap ..
  rw [reorder,show mean base L=mean P (L ∘ u) from mean_push ..]
  apply mean_congr_pos; intro a pa
  apply mean_congr_pos; intro o po
  change _=mean (pairedRow D (o,key o (v a))) f
  rw [valid a pa o po,pairedRow,mean_push,Stability.iid2,mean_joint]
  rfl

end
end ColorfulKK
