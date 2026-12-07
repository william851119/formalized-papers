import EmptyBoxes.Greedy
import EmptyBoxes.Windows

namespace EmptyBoxes
open Finset Real

/-- All integer-coded representatives with the size and separation required by
Claims 5 and 10. This test depends only on the bases. -/
def candidates {d : ℕ} (p : Fin d → ℕ) : Finset (TypeCode (∏ i,p i) × Descriptor p) :=
  univ.filter (fun z => (∏ i,p i)^8 ≤ typeD z.1 ∧ (∏ i,p i)^4+16≤16*(representative z.1 z.2).card)

def windowsFor {d : ℕ} {p : Fin d → ℕ} (z : TypeCode (∏ i,p i) × Descriptor p) :=
  hitStarts (2*(∏ i,p i)^15) ((∏ i,p i)^8) (representative z.1 z.2)

/-- The integer upper loop bound avoids computing logarithms. Once no targets
remain the state is stationary, and the proof bounds how many starts were used. -/
def preprocess {d : ℕ} (p : Fin d → ℕ) : Finset ℕ :=
  (greedy windowsFor (2*(∏ i,p i)^15) (candidates p) (900*(∏ i,p i)^4)).1

theorem sample_estimate {g : ℕ} (hg : 16≤g) :
    let K := ⌊900*(g:ℝ)^3*Real.log g⌋₊
    (1-1/(32*(g:ℝ)^3))^K*(g:ℝ)^28 < 1 := by
  let K := ⌊900*(g:ℝ)^3*Real.log g⌋₊
  let q := 32*(g:ℝ)^3
  have gr : (16:ℝ)≤g := by exact_mod_cast hg
  have gp : (0:ℝ)<g := by linarith
  have g1 : (1:ℝ)≤g := by linarith
  have g3 : (1:ℝ)≤(g:ℝ)^3 := one_le_pow₀ g1
  have q1 : (1:ℝ)≤q := by dsimp [q]; linarith
  have qp : 0<q := by linarith
  have half : 1/2 ≤ Real.log (g:ℝ) := by
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos gp)
    have small : 1/(g:ℝ)≤1/2 := by gcongr; linarith
    linarith [show 1/(g:ℝ)=(g:ℝ)⁻¹ by ring]
  have floor := Nat.lt_floor_add_one (900*(g:ℝ)^3*Real.log g)
  change 900*(g:ℝ)^3*Real.log g < (K:ℝ)+1 at floor
  have extra : 1≤4*(g:ℝ)^3*Real.log g := by
    nlinarith [mul_le_mul_of_nonneg_right g3 (show 0≤Real.log (g:ℝ) by linarith)]
  have needed : 28*Real.log g < (K:ℝ)/q := by
    rw [lt_div_iff₀ qp]
    dsimp [q]
    linarith
  have factor : 0≤1-1/q := by rw [sub_nonneg,div_le_one qp]; exact q1
  have bound : 1-1/q ≤ Real.exp (-(1/q)) := by linarith [Real.add_one_le_exp (-(1/q))]
  have logpow : (g:ℝ)^28=Real.exp (28*Real.log g) := by
    rw [show (28:ℝ)=(28:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log gp]
  change (1-1/q)^K*(g:ℝ)^28<1
  calc _ ≤ (Real.exp (-(1/q)))^K*(g:ℝ)^28 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ factor bound _) (by positivity)
       _ = Real.exp (-(K:ℝ)/q + 28*Real.log g) := by
         rw [logpow,←Real.exp_nat_mul,←Real.exp_add]
         congr 1; ring
       _ < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_div]; linarith)

theorem preprocess_spec {d : ℕ} (p : Fin d → ℕ) (hg : 16≤∏ i,p i) :
    let g := ∏ i,p i
    let X := preprocess p
    (X.card:ℝ)≤900*(g:ℝ)^3*Real.log g ∧ (∀ x∈X,x<2*g^15) ∧
      ∀ z∈candidates p, ∃ x∈X, x∈windowsFor z := by
  let g := ∏ i,p i
  let K := ⌊900*(g:ℝ)^3*Real.log g⌋₊
  let M := 2*g^15
  let q := 32*g^3
  let Y := candidates p
  let S := greedy windowsFor M Y
  have hg0 : 0<g := by change 16≤g at hg; omega
  have gp : (0:ℝ)<g := by exact_mod_cast hg0
  have gl : 0≤Real.log (g:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤g by omega))
  have hM : 0<M := by dsimp [M]; positivity
  have hq : 0<q := by dsimp [q]; positivity
  have valid (t) (ht : t∈Y) : windowsFor t⊆range M ∧ M≤q*(windowsFor t).card := by
    obtain ⟨_,sep,size⟩ := mem_filter.mp ht
    exact ⟨filter_subset _ _,claim10 _ _ sep size⟩
  have cnt : (Y.card:ℝ)≤(g:ℝ)^28 := by
    exact_mod_cast (Y.card_le_univ.trans (claim9 p hg))
  have error := greedy_decay windowsFor M hM hq valid K
  have qr : (0:ℝ)<q := by exact_mod_cast hq
  have minus : 0≤1-1/(q:ℝ) := by
    rw [sub_nonneg,div_le_one qr]; exact_mod_cast hq
  have small : ((S K).2.card:ℝ)<1 := by
    apply (error.trans (mul_le_mul_of_nonneg_left cnt (pow_nonneg minus _))).trans_lt
    simpa only [q,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using sample_estimate hg
  have emp : (S K).2=∅ := Finset.card_eq_zero.mp (by
    have : (S K).2.card<1 := by exact_mod_cast small
    omega)
  have upper : (K:ℝ) ≤ 900*(g:ℝ)^3*Real.log g := Nat.floor_le (by positivity)
  have fuel : K≤900*g^4 := by
    have l := Real.log_le_sub_one_of_pos gp
    have b : (K:ℝ)≤900*(g:ℝ)^4 := upper.trans (by calc
      _ ≤ 900*(g:ℝ)^3*g := by gcongr; linarith
      _ = _ := by ring)
    exact_mod_cast b
  have stable : preprocess p=(S K).1 := congrArg Prod.fst (greedy_stable windowsFor M fuel emp)
  dsimp only
  rw [stable]
  have spec := greedy_spec windowsFor M Y hM K
  refine ⟨(show ((S K).1.card:ℝ)≤K by exact_mod_cast spec.1).trans upper,spec.2.1,?_⟩
  intro z hz
  by_contra! no
  have existsZ : z∈(S K).2 := (spec.2.2 z).mpr ⟨hz,no⟩
  simp [emp] at existsZ

end EmptyBoxes
