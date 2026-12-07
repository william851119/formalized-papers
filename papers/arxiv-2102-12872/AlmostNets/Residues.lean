import AlmostNets.Character

namespace AlmostNets
open Finset
open scoped Classical
noncomputable section

/-- Every fiber of the digit sum has the same size because the distinguished
digit gives a section to the additive map. -/
theorem digit_fiber_card {q : ℕ} [NeZero q] {I : Type*} [Fintype I]
    (f : (I → ZMod q) →+ ZMod q) (onto : Function.Surjective f) (τ : ZMod q)
    (ni : Nonempty I) :
    Nat.card {a : I → ZMod q // f a=τ} = q^(Fintype.card I-1) := by
  classical
  rw [Nat.card_eq_fintype_card]
  have eq (u : ZMod q) :
      Fintype.card {a : I → ZMod q // f a=u} = Fintype.card {a : I → ZMod q // f a=τ} := by
    obtain ⟨c,hc⟩ := onto (τ-u)
    apply Fintype.card_congr
    exact ⟨fun a ↦ ⟨a+c,by rw [map_add,a.2,hc]; abel⟩,
      fun a ↦ ⟨a-c,by rw [map_sub,a.2,hc]; abel⟩,
      fun a ↦ Subtype.ext (add_sub_cancel_right _ _),
      fun a ↦ Subtype.ext (sub_add_cancel _ _)⟩
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm
  rw [Fintype.card_sigma] at h
  simp_rw [eq] at h
  simp only [Fintype.card_pi,Finset.prod_const,Finset.card_univ,ZMod.card,Finset.sum_const,
    nsmul_eq_mul,Nat.cast_id] at h
  have pos : 0<Fintype.card I := Fintype.card_pos_iff.mpr ni
  apply Nat.eq_of_mul_eq_mul_left (NeZero.pos q)
  rw [← h,← pow_succ',Nat.sub_add_cancel pos]

def digitDifference {d q : ℕ} [NeZero q] (I J K : Finset (Fin d)) :
    (I → ZMod q) →+ ZMod q where
  toFun a := weight J (extendDigits I a) - weight K (extendDigits I a)
  map_zero' := by simp [weight,extendDigits]
  map_add' a b := by
    have add (j : Fin d) : extendDigits I (a+b) j = extendDigits I a j + extendDigits I b j := by
      by_cases hj : j∈I <;> simp [hj,extendDigits]
    simp only [weight,add,Finset.sum_add_distrib]
    abel

theorem residue_boxes {d q : ℕ} [NeZero q] (I J K : Finset (Fin d)) (j : Fin d)
    (hi : j∈I) (hj : j∈J) (hk : j∉K) (v : ZMod q) :
    Nat.card {a : I → ZMod q // digitDifference I J K a=v} = q^(I.card-1) := by
  classical
  have onto : Function.Surjective (digitDifference (q:=q) I J K) := by
    intro t
    let a : I → ZMod q := fun i ↦ if (i : Fin d)=j then t else 0
    refine ⟨a,?_⟩
    have ev (l : Fin d) : extendDigits I a l = (if l=j then t else 0) := by
      by_cases hl : l=j
      · subst l; simp [extendDigits,a,hi]
      · by_cases h : l∈I <;> simp [a,extendDigits,h,hl]
    simp [digitDifference,weight,ev,hj,hk]
  have h := digit_fiber_card (digitDifference I J K) onto v ⟨⟨j,hi⟩⟩
  simpa only [Fintype.card_coe] using h

theorem residue_count {q d n : ℕ} [NeZero q] {m ε : ℝ} {P : Finset (Point d)}
    (net : IsAlmostNet q n m ε P) (B : BasicBox q d) (I J K : Finset (Fin d))
    (level : B.level+I.card=n) (j : Fin d) (hi : j∈I) (hj : j∈J) (hk : j∉K) (v : ZMod q) :
    let S := (P.filter (·∈B.carrier)).filter (fun x ↦
      digitDifference I J K (fun i ↦ ZMod.finEquiv q (B.digit (NeZero.pos q) x i))=v)
    (q:ℝ)^(I.card-1)*((1-ε)*m) ≤ S.card ∧ (S.card:ℝ) ≤ (q:ℝ)^(I.card-1)*((1+ε)*m) := by
  classical
  dsimp only
  let tag (x : Point d) (i : I) := B.digit (NeZero.pos q) x i
  let e : (I → Fin q) ≃ (I → ZMod q) := Equiv.piCongrRight (fun _ ↦ (ZMod.finEquiv q).toEquiv)
  let R (a : I → Fin q) := digitDifference I J K (e a)=v
  let T := univ.filter R
  let S := (P.filter (·∈B.carrier)).filter (fun x ↦ R (tag x))
  change _ ≤ (S.card:ℝ) ∧ (S.card:ℝ) ≤ _
  have ct : T.card=q^(I.card-1) := by
    let bij : ↥T ≃ {z : I → ZMod q // digitDifference I J K z=v} :=
      e.subtypeEquiv (fun a ↦ by simp [T,R])
    calc
      _ = Nat.card ↥T := by simp [Nat.card_eq_fintype_card]
      _ = _ := (Nat.card_congr bij).trans (residue_boxes I J K j hi hj hk v)
  have tally : S.card=∑ a ∈ T,(B.split I a).count P := by
    rw [Finset.card_eq_sum_card_fiberwise (f:=tag) (t:=T) (s:=S) (by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)]
    apply sum_congr rfl
    intro a ha
    rw [B.count_split I a (NeZero.pos q) P net.unitCube]
    apply congrArg Finset.card
    ext x
    change (x ∈ S.filter (fun z ↦ tag z=a)) ↔ x ∈ (P.filter (·∈B.carrier)).filter (fun z ↦ tag z=a)
    simp only [S,mem_filter]
    have hv : R a := (mem_filter.mp ha).2
    constructor
    · exact fun h ↦ ⟨h.1.1,h.2⟩
    · exact fun h ↦ ⟨⟨h.1,h.2.symm ▸ hv⟩,h.2⟩
  have b (a : I→Fin q) := net.boxes (B.split I a) ((B.split_level I a).trans level)
  rw [tally,Nat.cast_sum]
  constructor
  · simpa [ct] using sum_le_sum (s:=T) (fun a _ ↦ (b a).1)
  · simpa [ct] using sum_le_sum (s:=T) (fun a _ ↦ (b a).2)

end
end AlmostNets
