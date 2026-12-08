import BoxDichotomy.PointSegments

namespace BoxDichotomy.Intervals
open Finset
open scoped Classical
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Intersection of two closed intervals, expressed by their two cross inequalities. -/
def overlaps (a b : X→ℝ) (c d : Y→ℝ) (x : X) (y : Y) := a x≤d y ∧ c y≤b x

def endpoint (a b : X→ℝ) (x : X×Bool) := if x.2 then b x.1 else a x.1

omit [Fintype X] [Fintype Y] in
theorem endpoints_free (a b : X→ℝ) (c d : Y→ℝ) (valid : ∀x,a x≤b x)
    {s t : ℕ} (hs : 0<s) (free : Avoids (overlaps a b c d) s t) :
    Avoids (pointHit (endpoint a b) c d) (2*s-1) t := by
  classical
  rintro ⟨S,T,sc,tc,all⟩
  let D := S.image Prod.fst
  have incl : S ⊆ D ×ˢ (univ : Finset Bool) := fun z hz=>mem_product.mpr ⟨mem_image_of_mem _ hz,mem_univ _⟩
  have card := card_le_card incl
  rw [sc,card_product,card_univ,Fintype.card_bool] at card
  obtain ⟨C,sub,cc⟩ := exists_subset_card_eq (show s≤D.card by omega)
  apply free
  refine ⟨C,T,cc,tc,?_⟩
  intro x hx y hy
  obtain ⟨⟨z,f⟩,hit,rfl⟩ := mem_image.mp (sub hx)
  have inside := all _ hit _ hy
  cases f
  · exact ⟨inside.2,inside.1.trans (valid z)⟩
  · exact ⟨(valid z).trans inside.2,inside.1⟩

private def bit (p : Prop) : ℕ := if p then 1 else 0

private theorem two_hits (a b c d : ℝ) (_ab : a≤b) (_cd : c≤d) :
    2*bit (a≤d ∧ c≤b) ≤
      (bit (c≤a ∧ a≤d)+bit (c≤b ∧ b≤d))+(bit (a≤c ∧ c≤b)+bit (a≤d ∧ d≤b)) := by
  have ac := le_total a c
  have bd := le_total b d
  unfold bit
  split_ifs <;> first | omega | exfalso; tauto

private theorem endpoint_count (a b : X→ℝ) (c d : Y→ℝ) :
    incidences (pointHit (endpoint a b) c d) =
      ∑x,∑y,(bit (c y≤a x ∧ a x≤d y)+bit (c y≤b x ∧ b x≤d y)) := by
  simp only [incidences,card_filter,Fintype.sum_prod_type,Fintype.sum_bool,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  unfold bit pointHit endpoint
  simp only [Bool.false_eq_true,if_false,if_true]
  split_ifs <;> rfl

theorem propositionA_2 (a b : X→ℝ) (c d : Y→ℝ) (ab : ∀x,a x≤b x) (cd : ∀y,c y≤d y)
    {s t : ℕ} (hs : 0<s) (ht : 0<t) (nonempty : 0<Fintype.card X+Fintype.card Y)
    (free : Avoids (overlaps a b c d) s t) :
    incidences (overlaps a b c d)<4*(Fintype.card X*t+Fintype.card Y*s) := by
  have reverse : Avoids (overlaps c d a b) t s := by
    rintro ⟨S,T,sc,tc,hit⟩
    exact free ⟨T,S,tc,sc,fun x hx y hy=>(hit y hy x hx).symm⟩
  have b1 := point_degree (endpoint a b) c d (by omega : 0<2*s-1) ht (endpoints_free a b c d ab hs free)
  have b2 := point_degree (endpoint c d) a b (by omega : 0<2*t-1) hs (endpoints_free c d a b cd ht reverse)
  have both : 2*incidences (overlaps a b c d) ≤
      incidences (pointHit (endpoint a b) c d)+incidences (pointHit (endpoint c d) a b) := by
    rw [endpoint_count,endpoint_count,sum_comm (s:=(univ : Finset Y))]
    simp only [incidences,card_filter,mul_sum,←sum_add_distrib]
    exact sum_le_sum fun x _=>sum_le_sum fun y _=>two_hits _ _ _ _ (ab x) (cd y)
  simp only [Fintype.card_prod,Fintype.card_bool] at b1 b2
  have h1 : 2*s-1≤2*s := Nat.sub_le ..
  have h2 : 2*t-1≤2*t := Nat.sub_le ..
  have st : 0<Fintype.card X*t+Fintype.card Y*s := by
    by_cases x : Fintype.card X=0
    · simp only [x,zero_mul,zero_add] at nonempty ⊢; exact Nat.mul_pos nonempty hs
    · exact Nat.add_pos_left (Nat.mul_pos (Nat.pos_of_ne_zero x) ht) _
  nlinarith only [both,b1,b2,st,Nat.mul_le_mul_left (2*Fintype.card Y) h1,
    Nat.mul_le_mul_left (2*Fintype.card X) h2,Nat.mul_le_mul_left (2*Fintype.card X) (Nat.sub_le t 1),
    Nat.mul_le_mul_left (2*Fintype.card Y) (Nat.sub_le s 1)]

end
end BoxDichotomy.Intervals
