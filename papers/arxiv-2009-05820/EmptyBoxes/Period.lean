import EmptyBoxes.Descriptors

namespace EmptyBoxes
open Finset

theorem accepts_mod {d : ℕ} {p : Fin d → ℕ} (T : Descriptor p) (k : ℕ) :
    accepts T (k%((∏ i,p i)^3)) ↔ accepts T k := by
  apply forall_congr'
  intro i
  let m := p i^3
  have hdiv : m∣(∏ i,p i)^3 := pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem p (mem_univ i)) 3
  have eq : (T i).1.val+(k%((∏ i,p i)^3))*(T i).2.1.val ≡
      (T i).1.val+k*(T i).2.1.val [MOD m] :=
    (((Nat.mod_modEq _ _).of_dvd hdiv).mul_right _).add_left _
  dsimp only
  rw [←reverseDigits_mod (p i) 3 ((T i).1.val+k%((∏ i,p i)^3)*(T i).2.1.val),
    ←reverseDigits_mod (p i) 3 ((T i).1.val+k*(T i).2.1.val),show _%m=_%m from eq]

namespace GoodPair
variable {d n : ℕ} {p : Fin d → ℕ} (G : GoodPair p n)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)

/-- Within one period, the three next digits in one coordinate permute all
three-digit words because the step after division is coprime to the base. -/
noncomputable def digitPerm (i : Fin d) : Fin (p i^3) ≃ Fin (p i^3) := by
  let t := G.descriptor hp hinj i
  let f (v : Fin (p i^3)) : Fin (p i^3) :=
    ⟨reverseDigits (p i) 3 (t.1.val+v.val*t.2.1.val),reverseDigits_lt (hp i).pos _ _⟩
  apply Equiv.ofBijective f
  apply Finite.injective_iff_bijective.mp
  intro a b h
  have eq := congrArg (fun v : Fin (p i^3) => reverseDigits (p i) 3 v.val) h
  dsimp only [f] at eq
  simp only [reverseDigits_reverse (hp i).pos] at eq
  have eq' : a.val*t.2.1.val ≡ b.val*t.2.1.val [MOD p i^3] :=
    Nat.ModEq.add_left_cancel' _ eq
  have slope : (p i^3).Coprime t.2.1.val := by
    change (p i^3).Coprime (G.slope i%(p i^3))
    change (p i^3).gcd (G.slope i%(p i^3))=1
    rw [Nat.gcd_comm,←Nat.gcd_rec]
    exact G.slope_coprime hp hinj i
  have same := Nat.ModEq.cancel_right_of_coprime slope eq'
  exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] using same)

noncomputable def periodEquiv : Fin ((∏ i,p i)^3) ≃ (∀ i, Fin (p i^3)) :=
  (finCongr (by rw [Finset.prod_pow])).trans
    ((residueEquiv (fun i => p i^3) (fun i => pow_pos (hp i).pos _)
      (primePowerCoprime hp hinj (fun _ => 3))).trans
      (Equiv.piCongrRight (G.digitPerm hp hinj)))

theorem periodEquiv_digit (k : Fin ((∏ i,p i)^3)) (i : Fin d) :
    ((G.periodEquiv hp hinj k i):ℕ)=
      reverseDigits (p i) 3 ((G.descriptor hp hinj i).1.val+k.val*(G.descriptor hp hinj i).2.1.val) := by
  let t := G.descriptor hp hinj i
  let m := p i^3
  change reverseDigits (p i) 3 (t.1.val+k.val%m*t.2.1.val)=reverseDigits (p i) 3 (t.1.val+k.val*t.2.1.val)
  have eq : t.1.val+k.val%m*t.2.1.val ≡ t.1.val+k.val*t.2.1.val [MOD m] :=
    ((Nat.mod_modEq _ _).mul_right _).add_left _
  rw [←reverseDigits_mod (p i) 3 (t.1.val+k.val%m*t.2.1.val),
    ←reverseDigits_mod (p i) 3 (t.1.val+k.val*t.2.1.val),show _%m=_%m from eq]

/-- Exactly the independent choices of one digit in each allowed span occur
among the accepted indices of a complete period. -/
noncomputable def acceptedEquiv :
    {k : Fin ((∏ i,p i)^3) // accepts (G.descriptor hp hinj) k.val} ≃
    (∀ i, Fin (G.c i-G.b i)) := by
  let e := G.periodEquiv hp hinj
  have spec (k : Fin ((∏ i,p i)^3)) : accepts (G.descriptor hp hinj) k.val ↔
      ∀ i, G.b i ≤ (e k i).val ∧ (e k i).val < G.c i := by
    apply forall_congr'
    intro i
    rw [show (e k i).val=_ from G.periodEquiv_digit hp hinj k i]
    dsimp [descriptor]
    have := G.span i
    omega
  let embed (v : ∀ i,Fin (G.c i-G.b i)) (i : Fin d) : Fin (p i^3) :=
    ⟨G.b i+(v i).val, by have := (v i).isLt; have := G.top i; omega⟩
  refine {
    toFun := fun k i => ⟨(e k.val i).val-G.b i, by have := (spec k.val).mp k.property i; omega⟩
    invFun := fun v => ⟨e.symm (embed v),(spec _).mpr (fun i => by
      rw [e.apply_symm_apply]
      have := (v i).isLt
      have := G.span i
      dsimp [embed]
      omega)⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro k
    apply Subtype.ext
    apply e.injective
    rw [e.apply_symm_apply]
    funext i
    apply Fin.ext
    change G.b i+((e k.val i).val-G.b i)=(e k.val i).val
    have := (spec _).mp k.property i
    omega
  · intro v
    funext i
    apply Fin.ext
    dsimp only
    rw [e.apply_symm_apply]
    change G.b i+(v i).val-G.b i=(v i).val
    omega

theorem period_count : Fintype.card {k : Fin ((∏ i,p i)^3) // accepts (G.descriptor hp hinj) k.val}=G.widths := by
  rw [Fintype.card_congr (G.acceptedEquiv hp hinj),Fintype.card_pi]
  simp [widths]

end GoodPair
end EmptyBoxes
