import KKEntropy.Neighbors

namespace KKEntropy
open CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {Y X I : Type*} [Fintype Y] [Fintype X] [Fintype I]

/-- First draw the index of a rectangle and then draw a pair in that rectangle. -/
def indexedLaw (W : Law I) (P : I → Law X) : Law X where
  mass x := ∑ i, W.mass i * (P i).mass x
  nonneg x := sum_nonneg (fun i _ => mul_nonneg (W.nonneg i) ((P i).nonneg x))
  total := by rw [sum_comm]; simp [←mul_sum,Law.total]

theorem push_indexed (W : Law I) (P : I → Law X) (f : X→Y) :
    push (indexedLaw W P) f = indexedLaw W (fun i => push (P i) f) := by
  apply Law.ext_mass
  intro y
  simp only [push_mass,indexedLaw,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases eq : f x=y <;> simp [eq]

private theorem uniform_of_indicator (P : Law X) (S : Finset X) (ne : S.Nonempty) (a : ℝ)
    (h : ∀ x, P.mass x = if x∈S then a else 0) : P=uniform S ne := by
  have total := P.total
  simp only [h,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul] at total
  have scale : a=(S.card:ℝ)⁻¹ := by
    have pos : (0:ℝ)<S.card := Nat.cast_pos.mpr (card_pos.mpr ne)
    field_simp
    linarith
  apply Law.ext_mass
  intro x
  rw [h,scale,uniform_mass]

private theorem snd_mass (P : Law (Y×X)) (x : X) :
    (push P Prod.snd).mass x=∑ y, P.mass (y,x) := by
  rw [push_mass,Fintype.sum_prod_type]
  simp

/-- A balanced rectangle as defined immediately before Corollary 4.7.
`N y` is the set of all bad first-coordinate values for the fixed y. -/
structure Balanced (N : Y→Finset X) (S : Finset X) (T : Finset Y) : Prop where
  contains : ∀ y∈T, N y ⊆ S
  regular : ∃ r : ℕ, ∀ x∈S, (T.filter (fun y => x∈N y)).card=r

def goodPairs (N : Y→Finset X) (S : Finset X) (T : Finset Y) : Finset (Y×X) :=
  (T ×ˢ S).filter (fun z => z.2∉N z.1)

private theorem on_slice {α : Type*} [Fintype α] (D : Finset α) (p : α→Prop)
    [DecidablePred p] (v : ℝ) :
    (∑ z, if z∈D ∧ p z then v else 0) = ((D.filter p).card:ℝ)*v := by
  classical
  calc
    _ = ∑ z, if z∈D.filter p then v else 0 := by simp only [mem_filter]
    _ = _ := by rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]

private theorem slice_compl {α : Type*} (D : Finset α) (p : α→Prop)
    [DecidablePred p] [DecidablePred (fun x => ¬p x)] :
    (D.filter (fun x => ¬p x)).card = D.card-(D.filter p).card := by
  have h := Finset.card_filter_add_card_filter_not (s:=D) (p:=p)
  omega

/-- The two marginals of a uniformly chosen good pair are uniform on the
two sides of a balanced rectangle. -/
theorem balanced_good {N : Y→Finset X} {S : Finset X} {T : Finset Y}
    (bal : Balanced N S T) {c : ℕ} (reg : ∀ y, (N y).card=c)
    (ne : (goodPairs N S T).Nonempty) (sne : S.Nonempty) (tne : T.Nonempty) :
    let P := uniform (goodPairs N S T) ne
    push P Prod.fst=uniform T tne ∧ push P Prod.snd=uniform S sne := by
  obtain ⟨r,hr⟩ := bal.regular
  let a := ((goodPairs N S T).card:ℝ)⁻¹
  constructor
  · apply uniform_of_indicator _ _ _ ((S.card-c:ℕ)*a)
    intro y
    rw [fst_mass]
    by_cases hy : y∈T
    · simp only [uniform_mass,goodPairs,mem_filter,mem_product,hy,true_and,ite_true]
      rw [on_slice,slice_compl S (fun x => x∈N y)]
      have h : S.filter (fun x => x∈N y)=N y := by
        ext x
        simp only [mem_filter,and_iff_right_iff_imp]
        exact fun hx => bal.contains y hy hx
      rw [h,reg]
      rfl
    · simp [uniform_mass,goodPairs,hy]
  · apply uniform_of_indicator _ _ _ ((T.card-r:ℕ)*a)
    intro x
    rw [snd_mass]
    by_cases hx : x∈S
    · simp only [uniform_mass,goodPairs,mem_filter,mem_product,hx,and_true,ite_true]
      rw [on_slice,slice_compl T (fun y => x∈N y),hr x hx]
      rfl
    · simp [uniform_mass,goodPairs,hx]

/-- Following a uniform point of T by a uniformly chosen bad neighbor
also gives the uniform distribution on S. -/
theorem balanced_bad {N : Y→Finset X} {S : Finset X} {T : Finset Y}
    (bal : Balanced N S T) {c : ℕ} (hc : 0<c) (reg : ∀ y, (N y).card=c)
    (sne : S.Nonempty) (tne : T.Nonempty) :
    push (badLaw (uniform T tne) N hc (fun y _ => reg y)) Prod.snd=uniform S sne := by
  obtain ⟨r,hr⟩ := bal.regular
  let a := (T.card:ℝ)⁻¹/(c:ℝ)
  apply uniform_of_indicator _ _ _ ((r:ℝ)*a)
  intro x
  rw [snd_mass]
  have point (y : Y) :
      (badLaw (uniform T tne) N hc (fun y _ => reg y)).mass (y,x) =
        if y∈T ∧ x∈N y then a else 0 := by
    by_cases hy : y∈T <;> by_cases hn : x∈N y <;> simp [badLaw,uniform_mass,hy,hn,a]
  simp only [point]
  rw [on_slice]
  by_cases hx : x∈S
  · rw [if_pos hx,hr x hx]
  · have empty : T.filter (fun y => x∈N y)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y h
      exact hx (bal.contains y (mem_filter.mp h).1 (mem_filter.mp h).2)
    simp [empty,hx]

/-- Corollary 4.7. Choose a random balanced rectangle, then sample uniformly
from its good pairs. The rectangle distribution can have arbitrary weights. -/
theorem corollary4_7 (W : Law I) (N : Y→Finset X) {c : ℕ} (hc : 0<c)
    (reg : ∀ y, (N y).card=c) (S : I→Finset X) (T : I→Finset Y)
    (balanced : ∀ i, Balanced N (S i) (T i)) (good : ∀ i, (goodPairs N (S i) (T i)).Nonempty) :
    let P := indexedLaw W (fun i => uniform (goodPairs N (S i) (T i)) (good i))
    (c:ℝ) ≤ exp (nats (push P Prod.snd))-exp (nats P-nats (push P Prod.fst)) := by
  let Pᵢ := fun i => uniform (goodPairs N (S i) (T i)) (good i)
  let P := indexedLaw W Pᵢ
  have sides (i : I) : (S i).Nonempty ∧ (T i).Nonempty := by
    obtain ⟨z,hz⟩ := good i
    obtain ⟨hy,hx⟩ := mem_product.mp (mem_filter.mp hz).1
    exact ⟨⟨z.2,hx⟩,⟨z.1,hy⟩⟩
  let U := fun i => uniform (T i) (sides i).2
  let V := fun i => uniform (S i) (sides i).1
  have marg (i : I) : push (Pᵢ i) Prod.fst=U i ∧ push (Pᵢ i) Prod.snd=V i :=
    balanced_good (balanced i) reg (good i) (sides i).1 (sides i).2
  let B := fun i => badLaw (U i) N hc (fun y _ => reg y)
  have bs (i : I) : push (B i) Prod.snd=V i :=
    balanced_bad (balanced i) hc reg (sides i).1 (sides i).2
  let Q := badLaw (push P Prod.fst) N hc (fun y _ => reg y)
  have fst : push P Prod.fst=indexedLaw W U := by
    rw [show push P Prod.fst=_ from push_indexed ..]
    congr 1
    exact funext fun i => (marg i).1
  have mixture : Q=indexedLaw W B := by
    apply Law.ext_mass
    rintro ⟨y,x⟩
    by_cases edge : x∈N y
    · simp only [Q,badLaw,edge,if_true,fst,indexedLaw,B,div_eq_mul_inv,sum_mul,mul_assoc]
    · simp [Q,badLaw,edge,indexedLaw,B]
  have snd : push P Prod.snd=push Q Prod.snd := by
    rw [show push P Prod.snd=_ from push_indexed ..,mixture,push_indexed]
    congr 1
    exact funext fun i => (marg i).2.trans (bs i).symm
  have sep (z : Y×X) : P.mass z=0 ∨ Q.mass z=0 := by
    by_cases edge : z.2∈N z.1
    · exact Or.inl (by simp [P,Pᵢ,indexedLaw,uniform_mass,goodPairs,edge])
    · exact Or.inr (by simp [Q,badLaw,edge])
  have fsteq : push Q Prod.fst=push P Prod.fst := badLaw_fst ..
  have bound := disjoint_joint P Q fsteq.symm snd sep
  rw [fsteq,show nats Q=_ from badLaw_nats ..,add_sub_cancel_left,exp_log (Nat.cast_pos.mpr hc)] at bound
  exact le_sub_iff_add_le.mpr ((add_comm _ _).trans_le bound)

end
end KKEntropy
