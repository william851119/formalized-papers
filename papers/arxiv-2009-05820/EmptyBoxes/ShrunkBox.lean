import EmptyBoxes.GoodCoordinates
import Mathlib.Algebra.Order.Ring.Pow

namespace EmptyBoxes
open Finset
open scoped Classical
noncomputable section

/-- Volume factors for the two coordinatewise rescalings. -/
theorem prime_product_bounds {d : ℕ} (hd : 0<d) (p : Fin d → ℕ)
    (large : ∀ i, 2*d+1<p i) :
    (1/4:ℝ)≤∏ i,(1-2/(p i:ℝ)) ∧ (1/2:ℝ)≤∏ i,(1-1/(p i:ℝ)) := by
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  let x := 1-1/(2*(d:ℝ))
  have dr : (1:ℝ)≤d := by exact_mod_cast hd
  have xp : 0≤x := by dsimp [x]; rw [sub_nonneg,div_le_one (by positivity)]; linarith
  have bern : (1/2:ℝ)≤x^d := by
    have h := one_add_mul_sub_le_pow (show -1≤x by linarith) d
    dsimp [x] at h ⊢
    field_simp at h ⊢
    nlinarith
  have pos (i : Fin d) : (0:ℝ)<p i := by exact_mod_cast (show 0<p i by have := large i; omega)
  have each (i : Fin d) : x^2≤1-2/(p i:ℝ) ∧ x≤1-1/(p i:ℝ) := by
    have pi : 2*(d:ℝ)+2≤p i := by exact_mod_cast large i
    have h₂ : 2/(p i:ℝ)≤2/(2*(d:ℝ)+2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) pi
    have h₁ : 1/(p i:ℝ)≤1/(2*(d:ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    refine ⟨?_,by dsimp [x]; linarith⟩
    apply le_trans _ (sub_le_sub_left h₂ 1)
    dsimp [x]
    field_simp
    nlinarith only [dr]
  have a := prod_le_prod (s:=univ) (fun (_ : Fin d) _ => sq_nonneg x) (fun i _ => (each i).1)
  have b := prod_le_prod (s:=univ) (fun (_ : Fin d) _ => xp) (fun i _ => (each i).2)
  simp only [prod_const,card_univ,Fintype.card_fin] at a b
  rw [←pow_mul,Nat.mul_comm,pow_mul] at a
  exact ⟨by nlinarith only [a,bern,sq_nonneg (x^d-1/2)],bern.trans b⟩

/-- Claim 7 in its contrapositive form. Every clean coordinate admits
the three-digit local representation, and their product is a good box. -/
theorem claim7 {d n : ℕ} (hd : 0<d) (p : Fin d → ℕ) (large : ∀ i, 2*d+1<p i)
    (B : Box d) (unit : B.InUnit) (vol : B.vol=1/(n:ℝ))
    (clean : ∀ i, ¬BadInterval (p i) (B.lo i) (B.hi i)) :
    ∃ G : GoodPair p n, ∀ x, G.Mem x → B.Contains x := by
  have hp (i : Fin d) : 3≤p i := by have := large i; omega
  let g (i : Fin d) := Classical.choice (good_coordinate (hp i) (unit i).1
    (unit i).2.1 (unit i).2.2 (clean i))
  let width (i : Fin d) := (((g i).c:ℝ)-(g i).b)/(p i:ℝ)^((g i).k+3)
  have factor (i : Fin d) : 0≤1-2/(p i:ℝ) := by
    have pi : (3:ℝ)≤p i := by exact_mod_cast hp i
    rw [sub_nonneg,div_le_one (by linarith)]
    linarith
  have nonneg (i : Fin d) : 0≤width i := by
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (g i).span.le)) (by positivity)
  have inside (i : Fin d) : width i≤B.hi i-B.lo i := by
    dsimp [width]
    rw [sub_div]
    linarith [(g i).left,(g i).right]
  have cap : (∏ i,width i)≤B.vol := prod_le_prod (fun i _ => nonneg i) (fun i _ => inside i)
  have lo := prod_le_prod (s:=univ)
    (fun i _ => mul_nonneg (factor i) (sub_nonneg.mpr (unit i).2.1.le))
    (fun i _ => (g i).fraction)
  rw [prod_mul_distrib] at lo
  change (∏ i,(1-2/(p i:ℝ)))*B.vol≤∏ i,width i at lo
  have v := B.volume_pos unit
  have low := (mul_le_mul_of_nonneg_right (prime_product_bounds hd p large).1 v.le).trans lo
  rw [vol] at low cap
  have enough : 1/(4*(n:ℝ))≤∏ i,width i := by simpa only [one_div,mul_inv_rev, mul_comm] using low
  refine ⟨⟨fun i => (g i).k,fun i => (g i).a,fun i => (g i).b,fun i => (g i).c,
    fun i => (g i).address,fun i => (g i).span,fun i => (g i).top,enough,cap⟩,?_⟩
  intro x hx i
  exact ⟨(g i).left.trans_le (hx i).1,(hx i).2.trans (g i).right⟩

end
end EmptyBoxes
