import EmptyBoxes.Canonical

namespace EmptyBoxes
open Finset

theorem radical_interval {p : ℕ} (hp : 1<p) (k x b c : ℕ) :
    ((b:ℝ)/(p:ℝ)^k ≤ (radical p hp x:ℝ) ∧
      (radical p hp x:ℝ)<(c:ℝ)/(p:ℝ)^k) ↔
      b≤reverseDigits p k x ∧ reverseDigits p k x<c := by
  have base : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  let r := reverseDigits p k x
  have cell := (radical_cell hp k x r).mpr rfl
  rw [div_le_iff₀ (pow_pos base k),lt_div_iff₀ (pow_pos base k)] at cell ⊢
  constructor
  · rintro ⟨lo,hi⟩
    have h₁ : (b:ℝ)<r+1 := lo.trans_lt cell.2
    have h₂ : (r:ℝ)<c := cell.1.trans_lt hi
    have hn₁ : b<r+1 := by exact_mod_cast h₁
    exact ⟨by change b≤r; omega,by exact_mod_cast h₂⟩
  · rintro ⟨lo,hi⟩
    have h₁ : (b:ℝ)≤r := by exact_mod_cast lo
    have h₂ : (r:ℝ)+1≤c := by exact_mod_cast hi
    exact ⟨h₁.trans cell.1,cell.2.trans_le h₂⟩

theorem refinement_test {p : ℕ} (hp : 1<p) (k x a b c : ℕ) (coarse : reverseDigits p k x=a) :
    ((a:ℝ)/(p:ℝ)^k+(b:ℝ)/(p:ℝ)^(k+3) ≤ (radical p hp x:ℝ) ∧
      (radical p hp x:ℝ)<(a:ℝ)/(p:ℝ)^k+(c:ℝ)/(p:ℝ)^(k+3)) ↔
      b≤reverseDigits p 3 (x/p^k) ∧ reverseDigits p 3 (x/p^k)<c := by
  have pp : (p:ℝ)≠0 := by exact_mod_cast (show p≠0 by omega)
  have endpoint (t : ℕ) : (a:ℝ)/(p:ℝ)^k+(t:ℝ)/(p:ℝ)^(k+3) =
      ((a*p^3+t:ℕ):ℝ)/(p:ℝ)^(k+3) := by
    push_cast
    rw [pow_add]
    field_simp
  rw [endpoint b,endpoint c,radical_interval hp,reverseDigits_add,coarse]
  omega

/-- The four entries are the constant and slope in the three-digit residue ring,
followed by the first and the last included grid indices. -/
abbrev Descriptor {d : ℕ} (p : Fin d → ℕ) :=
  (i : Fin d) → Fin (p i^3) × Fin (p i^3) × Fin (p i^3) × Fin (p i^3)

def accepts {d : ℕ} {p : Fin d → ℕ} (T : Descriptor p) (k : ℕ) : Prop := ∀ i,
  let z := reverseDigits (p i) 3 ((T i).1.val+k*(T i).2.1.val)
  (T i).2.2.1.val ≤ z ∧ z ≤ (T i).2.2.2.val

instance {d : ℕ} {p : Fin d → ℕ} (T : Descriptor p) (k : ℕ) : Decidable (accepts T k) :=
  inferInstanceAs (Decidable (∀ _ : Fin d, _ ∧ _))

theorem descriptor_card {d : ℕ} (p : Fin d → ℕ) :
    Fintype.card (Descriptor p)=(∏ i,p i)^12 := by
  simp only [Descriptor,Fintype.card_pi,Fintype.card_prod,Fintype.card_fin]
  rw [←Finset.prod_pow]
  apply prod_congr rfl
  intro i _
  ring

namespace GoodPair
variable {d n : ℕ} {p : Fin d → ℕ} (G : GoodPair p n)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)

def slope (i : Fin d) := ∏ j∈univ.erase i,p j^G.k j

theorem step_eq (i : Fin d) : G.step=G.slope i*(p i^G.k i) :=
  (prod_erase_mul univ _ (mem_univ i)).symm

include hp hinj in
theorem slope_coprime (i : Fin d) : (p i^3).Coprime (G.slope i) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro j hj
  exact (((Nat.coprime_primes (hp i) (hp j)).mpr
    (hinj.ne (Finset.ne_of_mem_erase hj).symm)).pow_left _).pow_right _

noncomputable def descriptor : Descriptor p := fun i =>
  (⟨(G.start hp hinj/p i^G.k i)%(p i^3),Nat.mod_lt _ (pow_pos (hp i).pos _)⟩,
   ⟨G.slope i%(p i^3),Nat.mod_lt _ (pow_pos (hp i).pos _)⟩,
   ⟨G.b i,(G.span i).trans_le (G.top i)⟩,
   ⟨G.c i-1,by have := G.top i; have := G.span i; omega⟩)

theorem descriptor_spec (k : ℕ) :
    G.Mem (halton p hp (G.start hp hinj+k*G.step)) ↔ accepts (G.descriptor hp hinj) k := by
  let x := G.start hp hinj+k*G.step
  have coarse := (G.canonical_preimage hp hinj x).mpr ⟨k,rfl⟩
  apply forall_congr'
  intro i
  have eq := (radical_cell (hp i).one_lt (G.k i) x (G.a i)).mp (coarse i)
  change (_ ≤ (radical (p i) (hp i).one_lt x:ℝ) ∧ (radical (p i) (hp i).one_lt x:ℝ)<_) ↔ _
  rw [refinement_test (hp i).one_lt _ _ _ _ _ eq]
  have div : x/(p i^G.k i)=G.start hp hinj/(p i^G.k i)+k*G.slope i := by
    dsimp [x]
    rw [G.step_eq i,←mul_assoc,Nat.add_mul_div_right _ _ (pow_pos (hp i).pos _)]
  rw [div]
  let m := p i^3
  let u := G.start hp hinj/(p i^G.k i)
  let v := G.slope i
  have eqr : reverseDigits (p i) 3 (u+k*v)=reverseDigits (p i) 3 (u%m+k*(v%m)) := by
    have h : u+k*v ≡ u%m+k*(v%m) [MOD m] :=
      (Nat.mod_modEq _ _).symm.add ((Nat.mod_modEq _ _).symm.mul_left k)
    rw [←reverseDigits_mod (p i) 3 (u+k*v),←reverseDigits_mod (p i) 3 (u%m+k*(v%m)),show (u+k*v)%m=_ from h]
  change (G.b i ≤ reverseDigits (p i) 3 (u+k*v) ∧ reverseDigits (p i) 3 (u+k*v)<G.c i) ↔
    G.b i ≤ reverseDigits (p i) 3 (u%m+k*(v%m)) ∧ reverseDigits (p i) 3 (u%m+k*(v%m))≤G.c i-1
  rw [eqr]
  have := G.span i
  omega

end GoodPair

/-- Claim 1 and Definition 6. One finite family works for all box depths. -/
noncomputable def multiplierFamily {d : ℕ} (p : Fin d → ℕ) : Finset (Set ℕ) := by
  classical exact univ.image (fun T : Descriptor p => {k | accepts T k})

theorem claim1 {d : ℕ} (p : Fin d → ℕ) : (multiplierFamily p).card≤(∏ i,p i)^12 := by
  classical exact card_image_le.trans (by rw [card_univ,descriptor_card])

end EmptyBoxes
