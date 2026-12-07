import EmptyBoxes.Rounding

namespace EmptyBoxes
open Finset

/-- Rounded offset and positive step, encoded by their integer quotients.
The first quotient starts at zero, the second at one. -/
abbrev TypeCode (g : ℕ) := Fin (4*g^4) × Fin (4*g^11)

def typeA {g : ℕ} (t : TypeCode g) := 2*g^7*t.1.val
def typeD {g : ℕ} (t : TypeCode g) := 2*(t.2.val+1)

/-- Claim 2. Counting all codes allows the endpoints of the rounded
offset and step to coincide. -/
theorem claim2 {g : ℕ} (hg : 16≤g) : Fintype.card (TypeCode g)≤g^16 := by
  simp only [TypeCode,Fintype.card_prod,Fintype.card_fin]
  calc _ = 16*g^15 := by ring
       _ ≤ g*g^15 := Nat.mul_le_mul_right _ hg
       _ = _ := by ring

/-- Definition 7. Membership is decidable directly from the residue descriptor. -/
def representative {d : ℕ} {p : Fin d → ℕ} (t : TypeCode (∏ i,p i)) (T : Descriptor p) :
    Finset ℕ :=
  (range (2*(∏ i,p i)^15)).filter fun y =>
    typeA t ≤ y ∧ (y-typeA t)%(typeD t)=0 ∧ accepts T ((y-typeA t)/(typeD t))

theorem representative_spec {d : ℕ} {p : Fin d → ℕ} (t : TypeCode (∏ i,p i)) (T : Descriptor p) (y : ℕ) :
    y∈representative t T ↔ y<2*(∏ i,p i)^15 ∧ ∃ k, accepts T k ∧ y=typeA t+k*typeD t := by
  simp only [representative,mem_filter,mem_range,and_congr_right_iff]
  intro _
  have pos : 0<typeD t := by unfold typeD; omega
  constructor
  · rintro ⟨lo,md,acc⟩
    refine ⟨(y-typeA t)/(typeD t),acc,?_⟩
    have eq := Nat.div_add_mod' (y-typeA t) (typeD t)
    omega
  · rintro ⟨k,acc,rfl⟩
    simpa [Nat.mul_div_cancel _ pos] using acc

theorem claim9 {d : ℕ} (p : Fin d → ℕ) (hg : 16≤∏ i,p i) :
    Fintype.card (TypeCode (∏ i,p i) × Descriptor p) ≤ (∏ i,p i)^28 := by
  rw [Fintype.card_prod,descriptor_card]
  calc _ ≤ (∏ i,p i)^16*(∏ i,p i)^12 := Nat.mul_le_mul_right _ (claim2 hg)
       _ = _ := by ring

namespace GoodPair
variable {d : ℕ} {p : Fin d → ℕ} {s : ℕ} (hs : 0<s)
    (G : GoodPair p (budget (∏ i,p i) s))
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)

noncomputable def typeCode : TypeCode (∏ i,p i) := by
  let g := ∏ i,p i
  have hg : 0<g := prod_pos (fun i _ => (hp i).pos)
  have hn : 0<budget g s := by unfold budget; positivity
  have d₁ := G.step_lower (fun i => (hp i).pos) hs rfl
  have d₂ := G.step_upper (fun i => (hp i).pos) hn
  have a := G.start_lt hp hinj
  have a' : G.start hp hinj / (2*s*g^7) < 4*g^4 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    exact a.trans_le (d₂.trans_eq (by unfold budget g; ring))
  have hi : G.step/(2*s) ≤ 4*g^11 := by
    apply Nat.div_le_of_le_mul
    exact d₂.trans_eq (by unfold budget g; ring)
  have lo : 1≤G.step/(2*s) := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    have one : 1≤g^8 := pow_pos hg _
    calc _ = 2*s*1 := by ring
         _ ≤ 2*s*g^8 := Nat.mul_le_mul_left _ one
         _ ≤ _ := d₁)
  exact ⟨⟨_,a'⟩,⟨G.step/(2*s)-1,by change G.step/(2*s)-1<4*g^11; omega⟩⟩

theorem typeA_code : typeA (G.typeCode hs hp hinj)=roundedA (∏ i,p i) s (G.start hp hinj) := rfl

theorem typeD_code : typeD (G.typeCode hs hp hinj)=roundedD s G.step := by
  change 2*(G.step/(2*s)-1+1)=2*(G.step/(2*s))
  have h := G.step_lower (fun i => (hp i).pos) hs rfl
  have pos : 0<∏ i,p i := prod_pos (fun i _ => (hp i).pos)
  have lo : 1≤G.step/(2*s) := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    have := Nat.mul_le_mul_left (2*s) (show 1≤(∏ i,p i)^8 from pow_pos pos _)
    omega)
  omega

/-- Claim 4. The full periods before the endpoint supply at least γ⁴/8
indices, leaving the additional point needed to ignore the initial window. -/
theorem claim4 (hg : 16≤∏ i,p i) :
    (∏ i,p i)^4+16 ≤ 16*(representative (G.typeCode hs hp hinj) (G.descriptor hp hinj)).card := by
  let g := ∏ i,p i
  let N := budget g s
  let t := G.typeCode hs hp hinj
  let T := G.descriptor hp hinj
  let Y := representative t T
  let D := G.step
  let q := N*g/D
  have hg0 : 0<g := by change 16≤g at hg; omega
  have hn : 0<N := by dsimp [N,budget]; positivity
  have hD : 0<D := G.step_pos (fun i => (hp i).pos)
  have upper : D≤4*N := G.step_upper (fun i => (hp i).pos) hn
  have vbound : D*g^3≤4*N*G.widths := (G.volume_bounds (fun i => (hp i).pos) hn).1
  have fit : q*D≤N*g := Nat.div_mul_le_self _ _
  have two : N*g≤2*(q*D) := by
    have rem := Nat.mod_lt (N*g) hD
    have eq := Nat.div_add_mod' (N*g) D
    change q*D+(N*g)%D=N*g at eq
    have enough : 2*(4*N) ≤ N*g := by
      calc _ = N*8 := by ring
           _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    omega
  have count : q*G.widths ≤ Y.card := by
    let K := {k : Fin (g^3) // accepts T k.val}
    let idx (u : Fin q × K) := u.1.val*g^3+u.2.val.val
    let y (u : Fin q × K) := typeA t+idx u*typeD t
    have ir (u : Fin q × K) : idx u<q*g^3 := by
      calc _ < u.1.val*g^3+g^3 := Nat.add_lt_add_left u.2.val.isLt _
           _ = (u.1.val+1)*g^3 := by ring
           _ ≤ _ := Nat.mul_le_mul_right _ u.1.isLt
    have fp (u : Fin q × K) : y u∈Y := by
      apply (representative_spec _ _ _).mpr
      constructor
      · have a := (roundA_bounds hg0 hs (G.start hp hinj)).1.trans_lt (G.start_lt hp hinj)
        have dd := (roundD_bounds hs D).1
        have v : s*y u < (idx u+1)*D := by
          dsimp only [y,t]
          rw [G.typeA_code hs hp hinj,G.typeD_code hs hp hinj]
          have mv := Nat.mul_le_mul_left (idx u) dd
          change s*roundedA g s (G.start hp hinj)<D at a
          nlinarith only [mv,a]
        have w : (idx u+1)*D≤N*g*g^3 := by
          calc _ ≤ (q*g^3)*D := Nat.mul_le_mul_right D (ir u)
               _ = q*D*g^3 := by ring
               _ ≤ _ := Nat.mul_le_mul_right _ fit
        have bound : N*g*g^3=s*(2*g^15) := by dsimp [N,budget]; ring
        exact Nat.lt_of_mul_lt_mul_left (v.trans_le (w.trans_eq bound))
      · refine ⟨idx u,?_,rfl⟩
        apply (accepts_mod T (idx u)).mp
        change accepts T ((u.1.val*g^3+u.2.val.val)%g^3)
        simpa only [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt u.2.val.isLt] using u.2.property
    have inject : Function.Injective (fun u : Fin q × K => (⟨y u,fp u⟩ : Y)) := by
      intro u v eq
      have eqy := congrArg Subtype.val eq
      have eqi : idx u=idx v := by
        apply Nat.eq_of_mul_eq_mul_right (show 0<typeD t by unfold typeD; omega)
        exact Nat.add_left_cancel eqy
      have m := congrArg (·%g^3) eqi
      have w := congrArg (·/g^3) eqi
      have den := pow_pos hg0 3
      simp only [idx,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt u.2.val.isLt,Nat.mod_eq_of_lt v.2.val.isLt] at m
      have quot (a : Fin q × K) : idx a/g^3=a.1.val := by
        dsimp only [idx]
        rw [add_comm,Nat.add_mul_div_right _ _ den,Nat.div_eq_of_lt a.2.val.isLt,zero_add]
      rw [quot,quot] at w
      exact Prod.ext (Fin.ext w) (Subtype.ext (Fin.ext m))
    have cmp := Fintype.card_le_of_injective _ inject
    have card : Fintype.card K=G.widths := G.period_count hp hinj
    simpa only [Fintype.card_prod,Fintype.card_fin,card,Fintype.card_coe] using cmp
  have large : g^4≤8*(q*G.widths) := by
    apply Nat.le_of_mul_le_mul_right (c:=N) _ hn
    calc _ = N*g*g^3 := by ring
         _ ≤ (2*(q*D))*g^3 := Nat.mul_le_mul_right _ two
         _ = 2*q*(D*g^3) := by ring
         _ ≤ 2*q*(4*N*G.widths) := Nat.mul_le_mul_left _ vbound
         _ = _ := by ring
  have big : 16≤g^4 := le_trans (by change 16≤g; exact hg) (Nat.le_self_pow (by decide) _)
  change g^4+16≤16*Y.card
  omega

end GoodPair
end EmptyBoxes
